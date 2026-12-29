/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeZero

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-! # The sign of energy flux through a smoothed propagation cone -/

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

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

variable {K : Set Space} {t T c L R ε : ℝ} {a x : Space}
    {E : ℝ → Space → ℝ} {V : ℝ → Space → Space}

theorem weight_smooth (h : ε ≠ 0) (c R : ℝ) (a : Space) :
    ContDiff ℝ 1 (Function.uncurry (coneWeight ε c R a)) :=
  contDiff_coneWeight (k := 1) h

/-- The quadratic flux need only be bounded by a multiple of the
energy. The estimate includes the apex since the radius is smoothed. -/
theorem flux_sign (h : ε ≠ 0) (R : ℝ) (a : Space) {e : ℝ} {v : Space}
    (m : ‖v‖ ≤ c * e) :
    dt (coneWeight ε c R a) t x * e +
      fderiv ℝ (coneWeight ε c R a t) x v ≤ 0 := by
  let w := (smoothRadius ε a x)⁻¹ • (x-a)
  have b : ‖w‖ ≤ 1 := (norm_inv_smoothRadius_smul_sub_lt_one h a x).le
  have k : 0 ≤ c * e + ⟪w,v⟫ := by
    have j := (abs_real_inner_le_norm w v).trans
      (mul_le_of_le_one_left (norm_nonneg _) b)
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (j.trans m))
  have q := has_dt ((weight_smooth h c R a).differentiable one_ne_zero (t,x))
  rw [← q.deriv,(hasDerivAt_coneWeight_time t x).deriv,
    (hasFDerivAt_coneWeight_space h t x).fderiv]
  convert mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (smoothTransition.deriv_nonneg (R - smoothRadius ε a x - c * t))) k using 1
  simp [w,mul_add,mul_assoc,real_inner_smul_left,inner_sub_left]

theorem flux_bound (h : ε ≠ 0) (R : ℝ) (a : Space)
    (e : ContDiffAt ℝ 1 (Function.uncurry E) (t,x))
    (v : ContDiffAt ℝ 1 (V t) x)
    (m : ‖V t x‖ ≤ c * E t x)
    (b : dt E t x + fieldDiv (V t) x ≤ L * E t x) :
    dt (fun s y => coneWeight ε c R a s y * E s y) t x +
      fieldDiv (fun y => coneWeight ε c R a t y • V t y) x ≤
        L * (coneWeight ε c R a t x * E t x) := by
  let W := coneWeight ε c R a
  have q : ContDiffAt ℝ 1 (Function.uncurry W) (t,x) := (weight_smooth h c R a).contDiffAt
  have z : ContDiffAt ℝ 1 (W t) x := q.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have r := (has_dt (q.differentiableAt one_ne_zero)).mul
    (has_dt (e.differentiableAt one_ne_zero))
  have j : dt (fun s y => W s y * E s y) t x =
      dt W t x * E t x + W t x * dt E t x :=
    (has_dt (E := fun s y => W s y * E s y) ((q.mul e).differentiableAt one_ne_zero)).unique r
  rw [j,fieldDiv_smul (z.differentiableAt one_ne_zero) (v.differentiableAt one_ne_zero),
    QSRank.along]
  have u := flux_sign (t:=t) (x:=x) h R a m
  have f := mul_le_mul_of_nonneg_left b
    (show 0 ≤ W t x from coneWeight_nonneg t x)
  dsimp [W] at *
  linarith

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
