/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRegularitySup
public import PlasmaLean.Design.CircularMovingGraphMetric

/-! # Angular transport of elliptic coefficients and compactly supported loads -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

namespace AmbientShift

variable (P : AmbientShift) {U : Set Space} (mu : MeasurableSet U)
  (inv : ∀ t, P.move t '' U = U)


open scoped ContDiff

/-- Piola transform carrying a physical right hand side to the gradient tests. -/
def piolaMatrix (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  |(P.jac t x).det| • P.backward t x

theorem piolaMatrix_smooth : ContDiff ℝ ∞ (Function.uncurry P.piolaMatrix) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have eq : Function.uncurry P.piolaMatrix = fun p =>
      P.metric p.1 p.2 |>.comp (adj (P.jac p.1 p.2)) := by
    funext p
    apply ContinuousLinearMap.ext
    intro y
    have h := congrArg (fun A : Space →L[ℝ] Space => A.adjoint y) (P.jac_backward p.1 p.2)
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] at h
    change |(P.jac p.1 p.2).det| • P.backward p.1 p.2 y =
      |(P.jac p.1 p.2).det| • P.backward p.1 p.2
        ((P.backward p.1 p.2).adjoint ((P.jac p.1 p.2).adjoint y))
    rw [h]
  rw [eq]
  exact P.metric_smooth.clm_comp (adj.contDiff.comp P.jac_smooth)

/-- Simultaneously translate both slots of a matrix coefficient. -/
def shiftMatrix (A : Space → Space →L[ℝ] Space) (t : ℝ) (x : Space) : Space →L[ℝ] Space :=
  (P.piolaMatrix t x).comp ((A (P.move t x)).comp (P.backward t x).adjoint)

theorem shiftMatrix_regular {n : ℕ} {A : Space → Space →L[ℝ] Space}
    (ca : ContDiff ℝ n A) :
    ContDiff ℝ n (Function.uncurry (P.shiftMatrix A)) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact (P.piolaMatrix_smooth.of_le (by simp)).clm_comp
    ((ca.comp (P.smooth.of_le (by simp))).clm_comp
      (adj.contDiff.comp (P.backward_smooth.of_le (by simp))))

private theorem pull_grad (t : ℝ) (u : potentials) (x : Space) :
    gradient (P.pullTest (-t) u).val (P.move t x) =
      (P.backward t x).adjoint (gradient u.val x) := by
  have c : ContDiff ℝ 1 (P.pullTest (-t) u).val := (test_regularity _).1.of_le (by norm_num)
  have h := P.gradient_backward t x c
  have e : (P.pullTest (-t) u).val ∘ P.move t = u.val :=
    funext fun y => congrArg u.val (P.inverse t y)
  rw [e] at h
  exact h.symm

include mu inv

/-- A volume forcing term transforms by the Piola map on inverse-shifted tests. -/
theorem piola_test (t : ℝ) (F : Space → Space) (u : potentials) :
    (∫ x in U, ⟪F x,gradient (P.pullTest (-t) u).val x⟫) =
      ∫ x in U, ⟪P.piolaMatrix t x (F (P.move t x)),gradient u.val x⟫ := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt (P.move t) (P.jac t x) U x :=
    ((P.regular t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume mu d
    (P.homeomorph t).injective.injOn (fun x => ⟪F x,gradient (P.pullTest (-t) u).val x⟫)
  rw [inv] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  rw [P.pull_grad,ContinuousLinearMap.adjoint_inner_right,piolaMatrix,
    smul_apply,real_inner_smul_left]
  rfl

/-- Matrix transport formula on the dense set of test gradients. -/
theorem shiftMatrix_test (t : ℝ) (A : Space → Space →L[ℝ] Space) (u v : potentials) :
    (∫ x in U, ⟪A x (gradient (P.pullTest (-t) u).val x),
      gradient (P.pullTest (-t) v).val x⟫) =
    ∫ x in U, ⟪P.shiftMatrix A t x (gradient u.val x),gradient v.val x⟫ := by
  rw [P.piola_test mu inv t (fun x => A x (gradient (P.pullTest (-t) u).val x)) v]
  apply integral_congr_ae
  filter_upwards with x
  rw [P.pull_grad]
  rfl

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
