/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingShiftDomains

/-! # The Dirichlet metric of an ambient angular shift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace AmbientShift

open MeasureTheory
open scoped RealInnerProductSpace

variable (P : AmbientShift)

/-- Spatial derivative of the ambient action. -/
def jac (t : ℝ) (x : Space) := fderiv ℝ (P.move t) x

/-- Spatial derivative of the inverse action at the translated point. -/
def backward (t : ℝ) (x : Space) := P.jac (-t) (P.move t x)

/-- The pulled-back Dirichlet tensor. -/
def metric (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  |(P.jac t x).det| • (P.backward t x).comp (P.backward t x).adjoint

/-- The backward derivative is a left inverse. -/
theorem backward_jac (t : ℝ) (x : Space) :
    (P.backward t x).comp (P.jac t x) = ContinuousLinearMap.id ℝ Space := by
  have h : P.move (-t) ∘ P.move t = id := funext (P.inverse t)
  unfold backward jac
  rw [← fderiv_comp x ((P.regular _).differentiable (by simp) _)
    ((P.regular _).differentiable (by simp) _),h,fderiv_id]

/-- The backward derivative is also a right inverse. -/
theorem jac_backward (t : ℝ) (x : Space) :
    (P.jac t x).comp (P.backward t x) = ContinuousLinearMap.id ℝ Space := by
  simpa only [backward,neg_neg,P.inverse] using P.backward_jac (-t) (P.move t x)

/-- The spatial change of variables has nowhere vanishing Jacobian. -/
theorem det_ne_zero (t : ℝ) (x : Space) : (P.jac t x).det ≠ 0 := by
  intro hz
  have h := congrArg ContinuousLinearMap.det (P.backward_jac t x)
  have hc : ((P.backward t x).comp (P.jac t x)).det =
      (P.backward t x).det * (P.jac t x).det := LinearMap.det_comp _ _
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  rw [hc,di,hz,mul_zero] at h
  exact zero_ne_one h

private theorem smooth_det : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : ContDiff ℝ ∞
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_id.clm_apply contDiff_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

/-- Spatial derivatives vary smoothly with time and position. -/
theorem jac_smooth : ContDiff ℝ ∞ (Function.uncurry P.jac) := by
  have c : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Space => P.move p.1)) :=
    P.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact c.fderiv contDiff_snd (by simp)

/-- The inverse spatial derivative is smooth in the fixed reference chart. -/
theorem backward_smooth : ContDiff ℝ ∞ (Function.uncurry P.backward) :=
  P.jac_smooth.comp (contDiff_fst.neg.prodMk P.smooth)

/-- Smooth joint dependence of the Dirichlet tensor. -/
theorem metric_smooth : ContDiff ℝ ∞ (Function.uncurry P.metric) := by
  have adj : ContDiff ℝ ∞ (fun A : Space →L[ℝ] Space => A.adjoint) :=
    by
      let L : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
        ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      exact L.contDiff
  exact ((smooth_det.comp P.jac_smooth).abs (fun p => P.det_ne_zero p.1 p.2)).smul
    (P.backward_smooth.clm_comp (adj.comp P.backward_smooth))

/-- The untranslated Dirichlet metric is Euclidean. -/
theorem metric_zero (x : Space) : P.metric 0 x = ContinuousLinearMap.id ℝ Space := by
  have e : P.move 0 = id := funext P.zero
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [metric,backward,jac,e,di,ContinuousLinearMap.adjoint_id]

/-- Off a single compact set the metric never changes. -/
theorem metric_compact : ∃ L : Set Space, IsCompact L ∧ ∀ t x, x ∉ L →
    P.metric t x = ContinuousLinearMap.id ℝ Space := by
  obtain ⟨L,cp,fixed⟩ := P.compact
  refine ⟨L,cp,?_⟩
  intro t x hx
  have e (r) : P.jac r x = ContinuousLinearMap.id ℝ Space := by
    have h : P.move r =ᶠ[𝓝 x] id := by
      filter_upwards [cp.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact fixed r y hy
    rw [jac,h.fderiv_eq,fderiv_id]
  have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [metric,backward,fixed t x hx,e,di,ContinuousLinearMap.adjoint_id]

/-- Transform a pulled-back gradient by the inverse transpose. -/
theorem gradient_backward (t : ℝ) (x : Space) {u : Space → ℝ} (cu : ContDiff ℝ 1 u) :
    (P.backward t x).adjoint (gradient (u ∘ P.move t) x) = gradient u (P.move t x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp x (cu.differentiable one_ne_zero _) ((P.regular t).differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  have e := DFunLike.congr_fun (P.jac_backward t x) v
  exact congrArg (fderiv ℝ u (P.move t x)) e

/-- The Jacobian-weighted product of two physical gradients, expressed pointwise
through the two pulled-back potentials. -/
theorem metric_pair (t : ℝ) (x : Space) {u v : Space → ℝ}
    (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) :
    ⟪P.metric t x (gradient (u ∘ P.move t) x),gradient (v ∘ P.move t) x⟫ =
      |(P.jac t x).det| * ⟪gradient u (P.move t x),gradient v (P.move t x)⟫ := by
  rw [metric,smul_apply,real_inner_smul_left,ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right,P.gradient_backward t x cu,
    P.gradient_backward t x cv]

/-- Energy pairing on an invariant measurable domain, expressed in fixed coordinates. -/
theorem dirichlet_change (t : ℝ) {U : Set Space} (mu : MeasurableSet U)
    (inv : P.move t '' U = U) {u v : Space → ℝ} (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) :
    (∫ x in U, ⟪gradient u x,gradient v x⟫) =
      ∫ x in U, ⟪P.metric t x (gradient (u ∘ P.move t) x),gradient (v ∘ P.move t) x⟫ := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt (P.move t) (P.jac t x) U x :=
    ((P.regular t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume mu d
    (P.homeomorph t).injective.injOn (fun x => ⟪gradient u x, gradient v x⟫)
  rw [inv] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  exact (P.metric_pair t x cu cv).symm

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
