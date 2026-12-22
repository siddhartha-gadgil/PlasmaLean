/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFrameExtension

/-! # Complex test identities in a variable tangent frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric Filter Topology

def faceDir (U : Plane → Plane) (φ : Plane → ℂ) : Plane → ℂ :=
  fun z => fderiv ℝ φ z (U z)

theorem complex_tests {U V : Plane → Plane} {a b : Label} {w : Plane}
    (aa : AnalyticOnNhd ℝ a univ) (ab : AnalyticOnNhd ℝ b univ)
    (rep : ∀ z, a z • U z + b z • V z = w)
    (T : (Plane → ℂ) →ₗ[ℂ] ℂ) (φ : Plane → ℂ) (d : Differentiable ℝ φ) :
    T (faceDx φ w) = T (faceDir U ((fun z => (a z : ℂ))*φ)) +
      T (faceDir V ((fun z => (b z : ℂ))*φ)) -
      T ((fun z => ((direction U a z + direction V b z : ℝ) : ℂ))*φ) := by
  rw [← map_add,← map_sub]
  apply congrArg T
  funext z
  have lift (c : Label) (ac : AnalyticOnNhd ℝ c univ) :
      HasFDerivAt (fun y => (c y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ c z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (ac z trivial).differentiableAt.hasFDerivAt
  simp only [faceDx,faceDir,direction,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    fderiv_mul (lift a aa).differentiableAt (d z),
    fderiv_mul (lift b ab).differentiableAt (d z),(lift a aa).fderiv,(lift b ab).fderiv]
  rw [← rep z,map_add,map_smul,map_smul]
  simp [smul_eq_mul,Complex.real_smul]
  ring

end Persist

end PlasmaLean.Circular.Construction.Flow
