/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceKernel

/-! # Uniform first and scaled second derivatives of smoothed jump data -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F G : Space → E} {y z : Space} {K : ℝ}


theorem gradient_continuous (e : Squared g) : Continuous (gradient g) :=
  (toDual ℝ Space).symm.continuous.comp (e.smooth.continuous_fderiv one_ne_zero)

theorem gradient_bound (e : Squared g) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖gradient g x‖ ≤ K := by
  obtain ⟨C,c⟩ := (e.smooth.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (e.compact.fderiv ℝ)
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,fun x => ?_⟩
  rw [gradient,LinearIsometryEquiv.norm_map]
  exact (c x).trans (le_max_right _ _)

theorem gradient_scalar (e : Squared g) (h : 0 < r) (x : Space) :
    gradient (scalar r g) x = mean r (gradient g) x := by
  have j := e.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    e.smooth (show LocallyIntegrable (density r) volume from (smooth r).continuous.locallyIntegrable) x
  have c : LocallyIntegrable (fderiv ℝ g) volume :=
    (e.smooth.continuous_fderiv one_ne_zero).locallyIntegrable
  have eq : fderiv ℝ (scalar r g) x = ∫ y, density r (x-y) • fderiv ℝ g y := by
    apply j.fderiv.trans
    unfold convolution
    apply integral_congr_ae
    filter_upwards with y
    ext1 z
    change fderiv ℝ g y z * density r (x-y) = density r (x-y) * fderiv ℝ g y z
    exact mul_comm _ _
  rw [gradient,eq]
  erw [← (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
    (convolution_integrable c h x)]
  apply integral_congr_ae
  filter_upwards with y
  rw [map_smul]
  rfl

theorem scalar_slopes (e : Squared g) (h : 0 < r) (b : ∀ x, ‖gradient g x‖ ≤ K)
    (x : Space) : ‖gradient (scalar r g) x‖ ≤ K ∧
      ∀ z, ‖x-z‖ ≤ r → ‖gradient (scalar r g) x - gradient (scalar r g) z‖ ≤
        kernelL1/r * ‖x-z‖ * K := by
  have c : LocallyIntegrable (gradient g) volume := (gradient_continuous e).locallyIntegrable
  rw [gradient_scalar e h]
  refine ⟨mean_norm h fun y _ => b y,?_⟩
  intro z d
  rw [gradient_scalar e h]
  exact mean_delta h d (convolution_integrable c h x) (convolution_integrable c h z)
    fun y _ => b y

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
