/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterIntegralSmooth

/-! # Transport of smooth volume moments for charts regular on one cell -/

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

namespace Outer

namespace Slip

open Outer.Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def densityAt (R : ℝ → Space ≃ₜ Space) (φ : Space → ℝ) (t : ℝ) (x : Space) :=
  Material.J R t x * φ (R t x)

def moment (D : Set Space) (R : ℝ → Space ≃ₜ Space) (φ : Space → ℝ) (t : ℝ) :=
  ∫ x in D, densityAt R φ t x

theorem moment_eq (md : MeasurableSet D) (a : Regular R) (p : Oriented R t D) (φ : Space → ℝ) :
    moment D R φ t = ∫ x in R t '' D, φ x := by
  have c : ContDiff ℝ 2 (R t) := a.comp (contDiff_const.prodMk contDiff_id)
  have f (x : Space) (_ : x ∈ D) :=
    (c.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md f (R t).injective.injOn]
  apply setIntegral_congr_fun md
  intro x hx
  have r : 0 < (fderiv ℝ (R t) x).det := p _ (subset_closure hx)
  dsimp only
  rw [smul_eq_mul,abs_of_pos r]
  rfl

theorem density_smooth (a : Regular R) (c : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (Function.uncurry (densityAt R φ)) :=
  (smooth_J a).mul (c.comp (a.of_le (by norm_num)))

theorem density_rate (a : Regular R) (c : ContDiff ℝ 1 φ) (j : 0 < Material.J R t x) :
    dt (densityAt R φ) t x = Material.J R t x *
      fieldDiv (φ • spatialVelocity R t) (R t x) := by
  have i := (c.differentiable one_ne_zero (R t x)).hasFDerivAt.comp_hasDerivAt t
    (l:=φ) (rate_R a t x)
  have b := section_rate (t:=t) (x:=x) (density_smooth a c).contDiffAt
  have d := b.unique ((rate_J a t x).mul i)
  have s := (smooth_inverse a j).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have k : ContDiff ℝ 1 (Material.velocity R t) :=
    (smooth_velocity a).comp (contDiff_const.prodMk contDiff_id)
  have g : ContDiffAt ℝ 1 (spatialVelocity R t) (R t x) :=
    k.contDiffAt.comp _ s
  have e : fieldDiv (φ • spatialVelocity R t) (R t x) =
      fderiv ℝ φ (R t x) (Material.velocity R t x) + φ (R t x) * fieldDiv (spatialVelocity R t) (R t x) := by
    have y := fieldDiv_smul (c.differentiable one_ne_zero (R t x))
      (g.differentiableAt one_ne_zero)
    rw [QSRank.along,show spatialVelocity R t (R t x) = _ from
      congrArg (Material.velocity R t) ((R t).symm_apply_apply x)] at y
    exact y
  rw [d,e,Jdot_div a j]
  ring

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
