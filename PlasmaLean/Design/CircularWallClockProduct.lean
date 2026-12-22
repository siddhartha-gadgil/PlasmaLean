/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClockTest

/-! # Product tests with a variable clock and periodic coefficient extensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem clock_tests {U V : Plane → Plane} {a b w : Label} {u : Plane}
    (aa : AnalyticOnNhd ℝ a univ) (ab : AnalyticOnNhd ℝ b univ)
    (rep : ∀ z, a z • U z + b z • V z = w z • u)
    (T : FaceTest) (φ : Plane → ℂ) (d : Differentiable ℝ φ) :
    weightTest T w (faceDx φ u) = T (faceDir U ((fun z => (a z : ℂ))*φ)) +
      T (faceDir V ((fun z => (b z : ℂ))*φ)) -
      T ((fun z => ((direction U a z + direction V b z : ℝ) : ℂ))*φ) := by
  rw [← map_add,← map_sub]
  change T _ = T _
  apply congrArg T
  funext z
  have lift (c : Label) (ac : AnalyticOnNhd ℝ c univ) :
      HasFDerivAt (fun y => (c y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ c z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (ac z trivial).differentiableAt.hasFDerivAt
  simp only [faceDx,faceDir,direction,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    fderiv_mul (lift a aa).differentiableAt (d z),
    fderiv_mul (lift b ab).differentiableAt (d z),(lift a aa).fderiv,(lift b ab).fderiv]
  rw [← Complex.real_smul,← map_smul,← rep z,map_add,map_smul,map_smul]
  simp [smul_eq_mul,Complex.real_smul]
  ring

theorem periodic_extension {a : Label} (aa : AnalyticOnNhd ℝ a univ)
    (px : ∀ x t, a (x+2*π,t) = a (x,t)) (pu : ∀ x t, a (x,t+2*π) = a (x,t)) :
    ExtensionBound a :=
  weighted_extension (a := fun q => (a q : ℂ))
    (fun q v => (Complex.ofRealCLM.analyticAt _).comp (aa q v))
    ⟨fun s t => by simp [px],fun s t => by simp [pu]⟩

end PlasmaLean.Circular.Construction.Flow.Persist
