/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDRead

/-! # The Lorentz force and adiabatic pressure in matrix coordinates -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

def pressure (μ p γ : ℝ) (u : ℝ → Profile Index) (t : ℝ) (x : Space) :=
  μ*p*(N u t x)^γ

theorem inner_coord (w : Space) (i : Fin 3) : ⟪coordVec i,w⟫ = w i := by
  simp [coordVec]

theorem adjoint_coord (D : Space →L[ℝ] Space) (w : Space) (i : Fin 3) :
    D.adjoint w i = ∑ j, w j * D (coordVec i) j := by
  rw [← inner_coord,ContinuousLinearMap.adjoint_inner_right]
  simp [PiLp.inner_apply]

theorem force_coord (G : Space → Space) (Q : Space → ℝ) (x : Space) (i : Fin 3) :
    force G Q x i = fderiv ℝ G x (G x) i -
      (∑ j, G x j * fderiv ℝ G x (coordVec i) j) - fderiv ℝ Q x (coordVec i) := by
  rw [force,PiLp.sub_apply,PiLp.sub_apply,adjoint_coord,← inner_coord (_root_.gradient Q x),
    inner_gradient_right]
  simp

theorem pressure_coeff (μ p γ : ℝ) {z : State} (e : |z den| ≤ 1/4) :
    acoustic μ p γ z * clip z = μ*p * (γ * (number z)^(γ-1)) := by
  rw [acoustic,clip_eq e]
  have a : 0 < number z := (clip_eq e) ▸ clip_pos z
  rw [show γ-1 = γ-2+1 by ring,Real.rpow_add a,Real.rpow_one]
  ring

variable (c : ContDiffAt ℝ 2 (Function.uncurry u) (t,x)) (e : |u t x den| ≤ 1/4)
include c e

theorem pressure_rate (μ p γ : ℝ) (i : Fin 3) :
    fderiv ℝ (pressure μ p γ u t) x (coordVec i) =
      acoustic μ p γ (u t x) * clip (u t x) * column (jet u t x) i den := by
  have h : DifferentiableAt ℝ (N u t) x :=
    ((smooth_N c).differentiableAt (by norm_num)).comp x
      (differentiableAt_const t |>.prodMk differentiableAt_id)
  have n : 0 < N u t x := by rw [N,← clip_eq e]; exact clip_pos _
  have d := (h.hasFDerivAt.rpow_const (p := γ) (Or.inl n.ne')).const_mul (μ*p)
  rw [pressure_coeff μ p γ e,← space_N c]
  change fderiv ℝ (fun y => μ*p*(N u t y)^γ) _ _ = _
  rw [d.fderiv]
  simp [N,mul_assoc]

theorem force_contract (μ p γ : ℝ) (i : Fin 3) :
    force (G u t) (pressure μ p γ u t) x i =
      contract μ p γ (u t x) (jet u t x) (vel i) := by
  rw [force_coord,momentum_row,pressure_rate c e]
  have d (y) (j) :
      fderiv ℝ (G u t) x y j = jet u t x (0,y) (mag j) :=
    space_read c mag y j
  simp only [d]
  rfl

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
