/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMovedJump

/-! # Normal pressure jumps under spatial dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open CoilControl SmoothBoundary
open scoped RealInnerProductSpace

variable {L : ℝ}

theorem faceJac_dilate (T : Map3) (L : ℝ) :
    faceJac (L • T) = L^2 • faceJac T := by
  funext q
  simp only [faceJac,fderiv_const_smul_field,Pi.smul_apply,
    show ∀ (c : ℝ) (u : Plane →L[ℝ] Space) (x : Plane), (c • u) x = c • u x from
      fun _ _ _ => rfl,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  rw [← Real.sqrt_sq (sq_nonneg L),← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

theorem normalJump_dilate (pl : 0 < L) (T N : Map3) (F G : Space → Space) :
    normalJump (L • T) N (F ∘ fun x => L⁻¹ • x) (G ∘ fun x => L⁻¹ • x) =
      L • normalJump T N F G := by
  have e : pressureDifference (F ∘ fun x => L⁻¹ • x) (G ∘ fun x => L⁻¹ • x) =
      (fun x => pressureDifference F G (L⁻¹ • x)) := rfl
  funext q
  rw [normalJump,e,faceJac_dilate,fderiv_comp_smul]
  simp only [Pi.smul_apply,normalJump,smul_eq_mul,
    show ∀ (c : ℝ) (u : Space →L[ℝ] ℝ) (x : Space), (c • u) x = c • u x from
      fun _ _ _ => rfl,
    inv_smul_smul₀ pl.ne']
  field_simp

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
