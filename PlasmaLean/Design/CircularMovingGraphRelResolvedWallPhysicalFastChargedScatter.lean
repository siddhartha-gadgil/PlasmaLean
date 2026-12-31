/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedLocal

/-! # The angular kick process is diagonal in the species label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Charged
open MaxwellGroup Discrepancy.Comparison Discrepancy.Exterior
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {r r' : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (r i)} {h' : ∀ i, Measurable (r' i)}
    {pm : ∀ i, 0 < m i} {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η s : ℝ}

theorem scatter (h : ∀ i, Measurable (r i)) (h' : ∀ i, Measurable (r' i))
    (w : ∀ i, i ≠ 5 → r i = r' i) (δ : ℝ) (X : Total) :
    (multi h' δ).mix 1 (erase X) = erase ((multi h δ).mix 1 X) := by
  apply Lp.ext
  filter_upwards [erase_eq ((multi h δ).mix 1 X),(multi h δ).mix_ae 1 X,
    (multi h' δ).mix_ae 1 (erase X),
    ae_all_iff.mpr (fun k => ((multi h' δ).mp k).quasiMeasurePreserving.ae (erase_eq X))]
      with z j l m q
  rw [m,j,l]
  by_cases u : z.2.1 = 5
  · rw [ite_eq_left u,Finset.sum_eq_zero,zero_div]
    intro k _
    exact (q k).trans (ite_eq_left u)
  rw [ite_eq_right u]
  refine congrArg (· / 6) (Finset.sum_congr rfl (fun k _ => ?_))
  refine (q k).trans ((ite_eq_right u).trans ?_)
  apply congrArg (⇑X)
  simp only [Law.phase,multi,w _ u]

theorem Independent.gain (d : Independent G)
    (a : Source q T ρ M N P G) (b : Source q T ρ M N P (trim G))
    (h : ∀ i, Measurable (r i)) (h' : ∀ i, Measurable (r' i))
    (w : ∀ i, i ≠ 5 → r i = r' i) (δ t : ℝ) (X : Total) :
    b.gain h' δ t (erase X) = erase (a.gain h δ t X) := by
  unfold Source.gain rotateGain
  rw [d.spatial a b,scatter h h' w,map_add,map_smul]

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
