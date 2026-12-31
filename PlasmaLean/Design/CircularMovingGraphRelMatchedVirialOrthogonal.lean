/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialWinding

/-! # Identical total and plasma-only magnetic energy changes at launch -/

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

/-- The difference of magnetic energies is unaffected by removing
the externally imposed field. The two cross terms are equal. -/
theorem magnetic_difference (u : Traces v) (p : 0 < r)
    (m : cthickening r (outsideRegion v) ⊆ v.W) :
    (∫ x, ‖v.v.field v.H x‖^2) - (∫ x, ‖Residual.field v r x‖^2) =
      (∫ x, ‖selfField v x‖^2) - (∫ x, ‖smoothField r (selfField v) x‖^2) := by
  have b := winding_mem v
  have y := self_mem v
  have z := (mixing v p).1
  have hm : MemLp (v.v.field v.H) 2 volume := by
    simpa only [selfField,sub_add_cancel] using y.add b
  have fm : MemLp (Residual.field v r) 2 volume := z.add b
  have t : MemLp (change v r) 2 volume := z.sub y
  have h : Integrable (fun x => ⟪change v r x,v.H x⟫) :=
    (t.norm.integrable_mul b.norm).mono' (t.aestronglyMeasurable.inner b.aestronglyMeasurable) (ae_of_all _ (fun x =>
      norm_inner_le_norm (change v r x) (v.H x)))
  have eq (x : Space) :
      ‖v.v.field v.H x‖^2 - ‖Residual.field v r x‖^2 =
        (‖selfField v x‖^2 - ‖smoothField r (selfField v) x‖^2) -
          2 * ⟪change v r x,v.H x⟫ := by
    have g : v.v.field v.H x = selfField v x + v.H x := by
      simp only [selfField,Pi.sub_apply,sub_add_cancel]
    rw [g,Residual.field,Pi.add_apply,change,Pi.sub_apply,inner_sub_left,
      norm_add_sq_real,norm_add_sq_real]
    ring
  rw [← integral_sub hm.norm.integrable_sq fm.norm.integrable_sq]
  simp_rw [eq]
  have l : Integrable (fun x => ‖selfField v x‖^2 - ‖smoothField r (selfField v) x‖^2) :=
    y.norm.integrable_sq.sub z.norm.integrable_sq
  rw [integral_sub l (h.const_mul 2),
    integral_sub y.norm.integrable_sq z.norm.integrable_sq,
    integral_const_mul,winding_cancel u p m,mul_zero,sub_zero]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
