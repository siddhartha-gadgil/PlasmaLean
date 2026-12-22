/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Normal acceleration of a tangent field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem acceleration_bend {K N : Map3} {U : Plane → Plane} {X : Space → Space}
    (ak : AnalyticOnNhd ℝ K univ) (au : AnalyticOnNhd ℝ U univ)
    {z : Plane} (dx : DifferentiableAt ℝ X (K z))
    (vel : ∀ q, fderiv ℝ K q (U q) = X (K q))
    (normal : ∀ v, inner ℝ (fderiv ℝ K z v) (N z) = 0) :
    inner ℝ (fderiv ℝ X (K z) (X (K z))) (N z) = bend K N U z := by
  have h := ((ak z trivial).fderiv.differentiableAt.hasFDerivAt.clm_apply
    (au z trivial).differentiableAt.hasFDerivAt).fderiv
  rw [show (fun q => fderiv ℝ K q (U q)) = X ∘ K from funext vel,
    fderiv_comp z dx (ak z trivial).differentiableAt] at h
  have e : fderiv ℝ X (K z) (fderiv ℝ K z (U z)) =
      fderiv ℝ K z (fderiv ℝ U z (U z)) +
      fderiv ℝ (fderiv ℝ K) z (U z) (U z) := DFunLike.congr_fun h (U z)
  rw [vel z] at e
  rw [e,inner_add_left,normal,zero_add]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist
