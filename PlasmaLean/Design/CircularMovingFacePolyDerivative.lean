/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingDualCoercivity

/-! # Smooth real and imaginary Fourier tests and their angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open CoilControl CoilControl.Newton
open scoped ContDiff

variable (S : Finset FaceMode) (a : FaceMode → ℂ) {n : WithTop ℕ∞}

theorem facePoly_smooth : ContDiff ℝ n (facePoly S a) := by
  unfold facePoly faceWave CoilControl.Newton.wave embedPoint
  simp only [phaseK_apply,← Complex.ofRealCLM_apply]
  fun_prop

theorem facePoly_real_smooth : ContDiff ℝ n (fun q => (facePoly S a q).re) :=
  Complex.reCLM.contDiff.comp (facePoly_smooth S a)

theorem facePoly_imag_smooth : ContDiff ℝ n (fun q => (facePoly S a q).im) :=
  Complex.imCLM.contDiff.comp (facePoly_smooth S a)

theorem facePoly_real_periodic : SmoothBoundary.Periodic (fun q => (facePoly S a q).re) :=
  ⟨fun x y => congrArg Complex.re ((polynomial_periodic S a).1 x y),
    fun x y => congrArg Complex.re ((polynomial_periodic S a).2 x y)⟩

theorem facePoly_imag_periodic : SmoothBoundary.Periodic (fun q => (facePoly S a q).im) :=
  ⟨fun x y => congrArg Complex.im ((polynomial_periodic S a).1 x y),
    fun x y => congrArg Complex.im ((polynomial_periodic S a).2 x y)⟩

theorem facePoly_fderiv (d q : Plane) :
    fderiv ℝ (facePoly S a) q d =
    facePoly S (fun k => Complex.I * ((k.1:ℂ)*d.1 + (k.2:ℂ)*d.2) * a k) q :=
  congrFun (face_dx S a d) q

theorem facePoly_fst (q : Plane) :
    fderiv ℝ (facePoly S a) q (1,0) =
    facePoly S (fun k => Complex.I * (k.1:ℂ) * a k) q := by
  simp [facePoly_fderiv]

theorem facePoly_snd (q : Plane) :
    fderiv ℝ (facePoly S a) q (0,1) =
    facePoly S (fun k => Complex.I * (k.2:ℂ) * a k) q := by
  simp [facePoly_fderiv]

theorem facePoly_real_fderiv (d q : Plane) :
    fderiv ℝ (fun p => (facePoly S a p).re) q d = (fderiv ℝ (facePoly S a) q d).re := by
  change fderiv ℝ (Complex.reCLM ∘ facePoly S a) q d = _
  rw [((Complex.reCLM.hasFDerivAt).comp q (facePoly_diff S a q).hasFDerivAt).fderiv]
  rfl

theorem facePoly_imag_fderiv (d q : Plane) :
    fderiv ℝ (fun p => (facePoly S a p).im) q d = (fderiv ℝ (facePoly S a) q d).im := by
  change fderiv ℝ (Complex.imCLM ∘ facePoly S a) q d = _
  rw [((Complex.imCLM.hasFDerivAt).comp q (facePoly_diff S a q).hasFDerivAt).fderiv]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist
