/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerActual
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceAlternations

/-! # Equality with the full passage supremum on each transverse path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

theorem Good.sample_le (u : Good A i z) {N : ℕ} {t : ℕ → ℝ} (s : Samples A z N t)
    (b : |σ| = 1) :
    partialSum σ (fun j => side A z (t j)) N ≤ ((times A σ z).card : ℝ) := by
  have a : ContinuousOn (particlePosition z) I := u.cont.snd.fst
  have e := (Finset.range (N+1)).eventually_all.mpr fun j h =>
    sample_near a (s.time j (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
      (s.away j (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  obtain ⟨n,g,c⟩ := (e.and (u.eventual_count b)).exists
  let w (j : ℕ) := ⌈t j * ((n:ℝ)+1)⌉₊ - 1
  let v (j : ℕ) := side A z (instant (tick n j))
  have m (j : ℕ) (h : j < N) : w j ≤ w (j+1) := Nat.sub_le_sub_right
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right (s.order j h) (by positivity))) _
  have r : w N ≤ 10*(n+1) := by
    refine le_trans (Nat.sub_le _ _) (Nat.ceil_le.mpr ?_)
    push_cast
    exact mul_le_mul_of_nonneg_right (s.time N le_rfl).2 (by positivity)
  have l : partialSum σ (fun j => side A z (t j)) N =
      partialSum σ (fun j => v (w j)) N := by
    apply Finset.sum_congr rfl
    intro j h
    have b := Finset.mem_range.mp h
    change max (σ*(side A z (t j) - side A z (t (j+1)))) 0 =
      max (σ*(side A z (prior n (t j)) - side A z (prior n (t (j+1))))) 0
    rw [g j (Finset.mem_range.mpr (by omega)),g (j+1) (Finset.mem_range.mpr (by omega))]
  exact (l.trans_le (refinement σ v m r)).trans_eq c

theorem Good.passages_eq (h : Good A i z) (s : |σ| = 1) :
    passages A σ z = ((times A σ z).card : ℝ≥0∞) := by
  have e : ENNReal.ofReal ((times A σ z).card : ℝ) = ((times A σ z).card : ℝ≥0∞) := by simp
  rw [← e]
  apply le_antisymm
  · apply iSup_le
    intro n
    have j : Samples A z (10*(n+1)) (fun l => Kinetic.instant (tick n l)) :=
      ⟨fun l _ => (tick n l).property,fun _ k => Tally.order k,fun l _ => h.off (tick n l)⟩
    exact ENNReal.ofReal_le_ofReal (h.sample_le j s)
  obtain ⟨n,k⟩ := (h.eventual_count s).exists
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal k.ge)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
