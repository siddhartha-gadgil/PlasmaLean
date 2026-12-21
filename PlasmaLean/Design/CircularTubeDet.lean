/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeBounds


/-! # The determinant on the real slice -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

open Filter Topology

theorem real_det {P : Angles → Angles} {Q : Plane → Plane} {x : Plane}
    (agree : ∀ᶠ y in 𝓝 x, P (embedPoint y) = embedPoint (Q y))
    (dp : DifferentiableAt ℂ P (embedPoint x)) (dq : DifferentiableAt ℝ Q x) :
    (fderiv ℂ P (embedPoint x)).det = ((fderiv ℝ Q x).det : ℂ) := by
  let L : Plane →L[ℝ] Angles :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have d : HasFDerivAt embedPoint L x := L.hasFDerivAt
  have d' : HasFDerivAt embedPoint L (Q x) := L.hasFDerivAt
  have eq : P ∘ embedPoint =ᶠ[𝓝 x] embedPoint ∘ Q := agree
  have left := (dp.hasFDerivAt.restrictScalars ℝ).comp x d
  have right := d'.comp x dq.hasFDerivAt
  have act (v : Plane) :
      fderiv ℂ P (embedPoint x) (embedPoint v) = embedPoint (fderiv ℝ Q x v) :=
    DFunLike.congr_fun (left.unique (right.congr_of_eventuallyEq eq)) v
  have e := area_det (fderiv ℂ P (embedPoint x)) (embedPoint (1,0)) (embedPoint (0,1))
  rw [act,act] at e
  rw [plane_det_formula]
  simpa [area,embedPoint,mul_comm] using e.symm

end PlasmaLean.Circular.Construction.Flow.RotationSeries
