/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyRay

/-! # Derivative and curl identities for homologous plasma motion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {x y : Space} {k t T τ L C : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}
    {I : Set ℝ} {Z : ℝ → ℝ → Profile MHD.Index}

theorem radial_D (k t : ℝ) (x : Space) :
    fderiv ℝ (radial k t) x = (k / a k t) • ContinuousLinearMap.id ℝ Space := by
  change fderiv ℝ ((k / a k t) • (id : Space → Space)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_id]

theorem radial_div (k t : ℝ) (x : Space) :
    fieldDiv (radial k t) x = 3 * (k / a k t) := by
  rw [fieldDiv,radial_D,Fields.CylAlgebra.divOp_smul]
  simp [divOp,mul_comm]

theorem flux_D (k : ℝ) (B : Space → Space) (t : ℝ) (x : Space) :
    fderiv ℝ (flux k B t) x = (a k t)⁻¹ ^ 3 • fderiv ℝ B ((a k t)⁻¹ • x) := by
  change fderiv ℝ ((a k t)⁻¹ ^ 2 • fun y : Space => B ((a k t)⁻¹ • y)) x = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul,smul_smul,← pow_succ]

theorem flux_div (d : fieldDiv B ((a k t)⁻¹ • x) = 0) : fieldDiv (flux k B t) x = 0 := by
  unfold fieldDiv at *
  rw [flux_D,Fields.CylAlgebra.divOp_smul,d,mul_zero]

theorem flux_curl (d : fieldCurl B ((a k t)⁻¹ • x) = 0) : fieldCurl (flux k B t) x = 0 := by
  unfold fieldCurl at *
  rw [flux_D,Fields.CylAlgebra.curlOp_smul,d,smul_zero]

variable (e : 0 < a k t) (b : ContDiffAt ℝ 2 B ((a k t)⁻¹ • x))
include e b

theorem den_rate :
    MHD.jet (state k B) t x (1,radial k t x) MHD.den =
      -(3 * (k / a k t)) * (a k t)⁻¹ ^ 3 := by
  apply ray_component e b
  have h := (((a_rate k t).inv e.ne').pow 3).sub_const 1
  convert h using 1
  · rfl
  simp only [Pi.inv_apply]
  norm_num
  ring

theorem vel_rate (i : Fin 3) :
    MHD.jet (state k B) t x (1,radial k t x) (MHD.vel i) = 0 :=
  ray_component e b _ (hasDerivAt_const _ _)

theorem mag_rate (i : Fin 3) :
    MHD.jet (state k B) t x (1,radial k t x) (MHD.mag i) =
      -(2 * (k / a k t)) * flux k B t x i := by
  apply ray_component e b
  have h := (((a_rate k t).inv e.ne').pow 2).mul_const (B ((a k t)⁻¹ • x) i)
  convert h using 1
  · rfl
  simp only [flux,PiLp.smul_apply,smul_eq_mul,Pi.inv_apply]
  norm_num
  ring

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
