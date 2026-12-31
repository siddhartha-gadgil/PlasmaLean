/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialSource

/-! # Absolute integrability of the change paired with all winding sources -/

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

variable {I : Space → Space} {d : ℝ}

theorem source_bound (p : 0 < d) {x : Space} (h : ∀ y, I y ≠ 0 → d ≤ ‖x-y‖) (y : Space) :
    ‖currentKernel x y (I y)‖ ≤ (d^2)⁻¹ * ‖I y‖ := by
  apply (kernel_size x y (I y)).trans
  by_cases i : I y = 0
  · simp [i]
  gcongr
  exact h y i

theorem source_int (a : Integrable I) (p : 0 < d) {x : Space}
    (h : ∀ y, I y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (fun y => currentKernel x y (I y)) := by
  have c : Continuous (fun y : Space => x - y) := by fun_prop
  refine (a.norm.const_mul ((d^2)⁻¹)).mono' ?_ (ae_of_all _ (source_bound p h))
  exact (by fun_prop : Measurable (fun y : Space => (‖x-y‖^3)⁻¹)).aestronglyMeasurable.smul
    (continuous_cross.comp_aestronglyMeasurable
      (a.aestronglyMeasurable.prodMk c.aestronglyMeasurable))

/-- Absolute integrability justifying Fubini despite the singular kernel. -/
theorem pairing_int (a : Integrable I) (p : 0 < d) (g : 0 < r)
    (h : ∀ x ∈ cthickening r (outsideRegion v), ∀ y, I y ≠ 0 → d ≤ ‖x-y‖) :
    Integrable (Function.uncurry (fun x y => ⟪change v r x,currentKernel x y (I y)⟫))
      (volume.prod volume) := by
  have f := change_int v g
  have c : Continuous (fun z : Space × Space => z.1 - z.2) := by fun_prop
  have b : AEStronglyMeasurable (fun z : Space × Space => currentKernel z.1 z.2 (I z.2))
      (volume.prod volume) :=
    (by fun_prop : Measurable (fun z : Space × Space => (‖z.1-z.2‖^3)⁻¹)).aestronglyMeasurable.smul
      (continuous_cross.comp_aestronglyMeasurable
        (a.aestronglyMeasurable.comp_snd.prodMk c.aestronglyMeasurable))
  refine (f.norm.mul_prod (a.norm.const_mul ((d^2)⁻¹))).mono'
    (f.aestronglyMeasurable.comp_fst.inner b) ?_
  filter_upwards with z
  rcases z with ⟨x,y⟩
  change ‖⟪change v r x,currentKernel x y (I y)⟫‖ ≤ ‖change v r x‖ * ((d^2)⁻¹ * ‖I y‖)
  by_cases m : x ∈ cthickening r (outsideRegion v)
  · exact (norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (source_bound p (h x m) y) (norm_nonneg _))
  simp [change_zero g m]

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
