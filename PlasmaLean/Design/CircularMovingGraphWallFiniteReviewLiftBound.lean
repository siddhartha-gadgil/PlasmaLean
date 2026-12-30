/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewWindowPair
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewInterpolation
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditLift

/-! # Uniform height and cubic estimates for the chosen lift -/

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

namespace Audit
open FiniteLift WallVacuum

namespace Custom

variable {Ψ : Space ≃ₜ Space} {i o : CurvedFace} {W : Set Space}

namespace Collars

open Reduced Material

/-- The two supporting bands contribute additively to the cubic estimate. -/
private theorem cube_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ 4 * (x^3+y^3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

/-- Transfer a scalar fourth-moment estimate to a scaled lift. -/
private theorem scaled {x A B h r M K : ℝ} (m : 0 ≤ M) (k : 0 ≤ K)
    (a : A ≤ h) (b : B ≤ r) (p : 0 ≤ h) (t : 0 ≤ B)
    (e : x^3 ≤ K * A * B) : (M*x)^3 ≤ M^3 * K * h * r := by
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg m _)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left a (mul_nonneg (pow_nonneg m _) k)) b t
    (mul_nonneg (mul_nonneg (pow_nonneg m _) k) p)

/-- One constant for the linear and cubic estimates, fixed before both
normal labels. The cubic error is small relative to the weighted half-order
trace cost as the fourth Fourier moment tends to zero. -/
theorem lifted (pair : Collars Ψ i o W) (h : RegularMove Ψ) :
    ∃ L > (0:ℝ), ∀ f g : Label, Fourth f → Fourth g →
      let Z := pair.lift (f,g)
      ∃ h : ℝ,
        ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ WallMotion i o Ψ W f g Z Z Z ∧
        (∀ q, Z (movedPoint Ψ i q) = f q • movedNormal Ψ i q) ∧
        (∀ q, Z (movedPoint Ψ o q) = g q • movedNormal Ψ o q) ∧
        0 ≤ h ∧ (∀ y, ‖Z y‖ + ‖fderiv ℝ Z y‖ ≤ h) ∧
        h ≤ L * (size 1 f + size 1 g) ∧
        h ≤ L * (size 4 f + size 4 g) ∧
        h^3 ≤ L * (size 4 f + size 4 g) * (i.loadHalf f + o.loadHalf g) := by
  obtain ⟨M,pM,N,pN,both⟩ := pair.joint h
  obtain ⟨I,pI,ci⟩ := interpolate_fourth i
  obtain ⟨J,pJ,co⟩ := interpolate_fourth o
  let L := max 1 (max (M+N) (4 * (M^3*I+N^3*J)))
  have l₁ : M+N ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l₃ : 4 * (M^3*I+N^3*J) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,one_pos.trans_le (le_max_left _ _),fun f g hf hg => ?_⟩
  obtain ⟨cz,kz,mz,zf,zg,z⟩ := both f g hf hg
  have x := mul_nonneg pM (size_nonneg 1 f)
  have y := mul_nonneg pN (size_nonneg 1 g)
  have a := size_nonneg 4 f
  have b := size_nonneg 4 g
  have s := add_nonneg a b
  have r := i.loadHalf_nonneg f
  have t := o.loadHalf_nonneg g
  refine ⟨_,cz,kz,mz,zf,zg,add_nonneg x y,z,?_,?_,?_⟩
  · have lf := size_nonneg 1 f
    have lg := size_nonneg 1 g
    refine le_trans ?_ (mul_le_mul_of_nonneg_right l₁ (add_nonneg lf lg))
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right lg) pM)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lf) pN)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right l₁ s)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((hf.mono (by norm_num : 1 ≤ (4:ℕ)) (by norm_num)).trans (le_add_of_nonneg_right b)) pM)
      (mul_le_mul_of_nonneg_left
      ((hg.mono (by norm_num : 1 ≤ (4:ℕ)) (by norm_num)).trans (le_add_of_nonneg_left a)) pN)
  refine (cube_sum x y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₃ s)
    (add_nonneg r t))
  have i' := scaled pM pI (le_add_of_nonneg_right b) (le_add_of_nonneg_right t)
    s r (ci f hf)
  have o' := scaled pN pJ (le_add_of_nonneg_left a) (le_add_of_nonneg_left r)
    s t (co g hg)
  exact (mul_le_mul_of_nonneg_left (add_le_add i' o') (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

end Collars

end Custom
end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
