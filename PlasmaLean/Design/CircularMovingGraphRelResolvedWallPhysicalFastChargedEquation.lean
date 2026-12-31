/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedScatter

/-! # Projected mild evolution drives the identical Maxwell history -/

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

theorem current_eq (n : q 5 = 0) (X : Total) (m : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) :
    Species.current m q pm (erase X) = Species.current m q pm X := by
  apply Lp.ext
  filter_upwards [Species.current_eq m q pm (erase X),Species.current_eq m q pm X,
    Measure.ae_ae_of_ae_prod (erase_eq X)] with z a b c
  rw [a,b]
  apply integral_congr_ae
  filter_upwards [c] with y j
  rw [j]
  split
  · rename_i h
    change y.1 = 5 at h
    rw [Species.weight,h,n,zero_smul,zero_smul,smul_zero]
  · rfl

theorem charge_eq (n : q 5 = 0) (X : Total) (φ : ScalarTest) :
    Species.charge q (erase X) φ = Species.charge q X φ := by
  rw [Species.charge_eq,Species.charge_eq]
  apply integral_congr_ae
  filter_upwards [erase_eq X] with z h
  rw [h]
  split
  · rename_i j
    rw [j,n,zero_smul,zero_smul,smul_zero]
  · rfl

theorem Independent.equation
    (d : Independent G) (b : Source q T ρ M N P (trim G))
    (h' : ∀ i, Measurable (r' i)) (w : ∀ i, i ≠ 5 → r i = r' i)
    (g : Pulse a h m pm κ p D δ R x₀ u₀ u f) :
    Solves (flights m q pm κ p D 1 u) (ρ+δ⁻¹)
      (b.gain h' δ) (erase x₀) T (fun t => erase (f t)) := by
  have b₀ := g.evolution.equation.project (Pulse.gain a h δ)
    (streams m q pm κ p D 1 ENNReal.one_ne_top u) erase
    (fun s t x => mask_flight m q pm κ p D _ s t u slots x)
  refine ⟨b₀.cont,fun t ht => ?_⟩
  rw [b₀.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact congrArg (carry _ _ s t) (d.gain a b h h' w δ s (f s)).symm

end Charged

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
