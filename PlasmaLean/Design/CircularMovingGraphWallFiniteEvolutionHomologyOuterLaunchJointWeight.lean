/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointOrbit

/-! # Elliptic angular weights from the two coordinate jets -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

open FourierTest

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : (Plane → ℝ) → E} {L : ℝ → (Plane → ℝ) → ℝ} {t : ℝ}



namespace JointOrbit

def weight (k : FaceMode) := 1 + (k.1:ℝ)^10 + (k.2:ℝ)^10

theorem weight_pos (k : FaceMode) : 0 < weight k := by
  unfold weight
  positivity

theorem weight_bound (k : FaceMode) : R k 0 ^ 10 ≤ 3^10 * weight k := by
  have u := one_le k 0
  have h : min (R k 0) (R 0 0) = 1 := by
    rw [show R 0 0 = 1 by simp [R],min_eq_right u]
  have a := real_translation_decay 10 k 0 1 (B:=weight k)
  rw [h,mul_one,mul_one,abs_one,one_mul,norm_iterated_translate,norm_iterated_translate] at a
  have m : Even 10 := by decide
  have x : 0 ≤ (k.1:ℝ)^10 := by positivity
  have y : 0 ≤ (k.2:ℝ)^10 := by positivity
  apply a <;> simp [weight,m.pow_abs] <;> linarith

def coefficient (M : (Plane → ℝ) → E) (T : E →L[ℝ] ℝ) (k : FaceMode) :=
  R k 0 ^ 7 * T (M (probe k)) / weight k

theorem majorant (a : JointOrbit M L) :
    ∃ C > (0:ℝ), ∀ (T : E →L[ℝ] ℝ) (k : FaceMode), coefficient M T k ^ 2 ≤
      (C * ‖T‖)^2 * (1 / R k 0 ^ 4) := by
  obtain ⟨B,p,h⟩ := a.bound
  refine ⟨3^10 * B * (‖signedPart‖+1),by positivity,fun T k => ?_⟩
  have w := weight_pos k
  have r := zero_lt_one.trans_le (one_le k 0)
  have f := h _ (probe_smooth k) (probe_periodic k) _ (mul_nonneg (norm_nonneg _) r.le)
    (probe_bound k)
  have z : |T (M (probe k))| ≤ ‖T‖ * (B * ((‖signedPart‖+1) * R k 0)) :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (f.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) r.le) p.le)) (norm_nonneg _))
  have l : |coefficient M T k| * R k 0 ^ 2 ≤ 3^10 * B * (‖signedPart‖+1) * ‖T‖ := by
    rw [coefficient,abs_div,abs_of_pos w,abs_mul,abs_of_pos (by positivity : 0 < R k 0 ^ 7),
      div_mul_eq_mul_div,div_le_iff₀ w]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity))
      (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_right (weight_bound k)
      (show 0 ≤ B * (‖signedPart‖+1) * ‖T‖ by positivity) using 1 <;> ring
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  convert pow_le_pow_left₀ (by positivity) l 2 using 1
  rw [mul_pow,sq_abs]
  ring

end JointOrbit

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
