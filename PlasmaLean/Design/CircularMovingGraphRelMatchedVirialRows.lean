/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialWork

/-! # Mean stresses agree in all reference directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

/-- The reference gas is covered by the same closed tube that
contains the entire support of the magnetic change. -/
theorem cover (v : Device τ β) (r : ℝ) :
    cthickening r (faces v) ⊆ cthickening r (outsideRegion v) := by
  have s : faces v ⊆ closure (outsideRegion v) := union_subset
    (frontier_subset_closure.trans (v.v.nested.trans subset_closure)) frontier_subset_closure
  simpa only [cthickening_closure] using cthickening_subset_of_subset r s

/-- The uncorrected pressure vanishes beyond the thickened outer plasma. -/
theorem no_pressure (J : Gaps u) (h : 0 < r) {x : Space}
    (m : x ∉ cthickening r (outsideRegion v)) : J.pressure r x = 0 := by
  have n : x ∉ outsideRegion v := fun t => m
    (thickening_subset_cthickening _ _ (self_subset_thickening h _ t))
  rw [pressure_off J h (fun t => m (cover v r t)),TraceVacuum.pressure,
    piecewise_eq_of_notMem _ _ _ (mt (@v.v.dom.nested x) n),
    piecewise_eq_of_notMem _ _ _ n]

/-- Both the full pressure tensor and the full magnetic stress
are used, before subtracting the imposed field. -/
theorem rows (p : 0 < r) (a : Correction J r M S)
    (sub : cthickening r (outsideRegion v) ⊆ v.W)
    (d : ∀ x ∈ v.W, ∀ e, fieldDiv (LaunchStress.corrected J r S e) x = 0)
    (e f : Space) :
    Integrable (fun x => ⟪LaunchStress.corrected J r S e x - reference v x e,f⟫) ∧
      (∫ x, ⟪LaunchStress.corrected J r S e x - reference v x e,f⟫) = 0 := by
  have cp : IsCompact (cthickening r (outsideRegion v)) := by
    rw [← cthickening_closure]
    exact v.v.dom.co.cthickening
  refine work v.wall.wall.op cp sub ?_ (weak_difference p a d e) f
  intro x m
  have l := norm_of_diag (a.symmetric x) (a.bound x) e
  rw [no_pressure J p m,mul_zero,zero_mul] at l
  have z := norm_eq_zero.mp (le_antisymm l (norm_nonneg _))
  rw [LaunchStress.corrected,stress_off J p (fun t => m (cover v r t)),z,add_zero,sub_self]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
