/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteLiftJoint

/-! # Finite graph displacements with cubic error controlled by surface energy -/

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
namespace FiniteLift


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    {v : TraceVacuum l j A B G F} {H : Space → Space} {μ p q b : ℝ}
    {i o : CurvedFace} {U V D W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

private theorem cube_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^3 ≤ 4 * (x^3+y^3) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y))]

private theorem scaled {x A B h r M K : ℝ} (m : 0 ≤ M) (k : 0 ≤ K)
    (a : A ≤ h) (b : B ≤ r) (p : 0 ≤ h) (t : 0 ≤ B)
    (e : x^3 ≤ K * A * B) : (M*x)^3 ≤ M^3 * K * h * r := by
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left e (pow_nonneg m _)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left a (mul_nonneg (pow_nonneg m _) k)) b t
    (mul_nonneg (mul_nonneg (pow_nonneg m _) k) p)

/-- One constant for the linear and cubic estimates, fixed before both
normal labels. The cubic error is small relative to the reference quadratic
form as the order-seven Fourier size tends to zero. -/
theorem pair (u : WallData v H μ p q b i o U V D W Ψ C) :
    ∃ L > (0:ℝ), ∀ f g : Label, Regular f → Regular g →
      ∃ (Z : Space → Space) (h : ℝ),
        ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧ WallMotion i o Ψ W f g Z Z Z ∧
        (∀ q, Z (movedPoint Ψ i q) = f q • movedNormal Ψ i q) ∧
        (∀ q, Z (movedPoint Ψ o q) = g q • movedNormal Ψ o q) ∧
        0 ≤ h ∧ (∀ y, ‖Z y‖ + ‖fderiv ℝ Z y‖ ≤ h) ∧
        h ≤ L * (size 7 f + size 7 g) ∧
        h^3 ≤ L * (size 7 f + size 7 g) * (weightedRow i f f + weightedRow o g g) := by
  obtain ⟨M,pM,N,pN,both⟩ := joint u
  obtain ⟨I,pI,ci⟩ := cubic_row i
  obtain ⟨J,pJ,co⟩ := cubic_row o
  let L := max 1 (max (M+N) (4 * (M^3*I+N^3*J)))
  have l₁ : M+N ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have l₃ : 4 * (M^3*I+N^3*J) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,one_pos.trans_le (le_max_left _ _),fun f g hf hg => ?_⟩
  obtain ⟨Z,cz,kz,mz,zf,zg,z⟩ := both f g hf hg
  have x := mul_nonneg pM (size_nonneg 1 f)
  have y := mul_nonneg pN (size_nonneg 1 g)
  have a := size_nonneg 7 f
  have b := size_nonneg 7 g
  have s := add_nonneg a b
  have r := weightedRow_nonneg i f
  have t := weightedRow_nonneg o g
  refine ⟨Z,_,cz,kz,mz,zf,zg,add_nonneg x y,z,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right l₁ s)
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((hf.mono (by norm_num : 1 ≤ (7:ℕ)) le_rfl).trans (le_add_of_nonneg_right b)) pM)
      (mul_le_mul_of_nonneg_left
      ((hg.mono (by norm_num : 1 ≤ (7:ℕ)) le_rfl).trans (le_add_of_nonneg_left a)) pN)
  refine (cube_sum x y).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l₃ s)
    (add_nonneg r t))
  have i' := scaled pM pI (le_add_of_nonneg_right b) (le_add_of_nonneg_right t)
    s r (ci f hf)
  have o' := scaled pN pJ (le_add_of_nonneg_left a) (le_add_of_nonneg_left r)
    s t (co g hg)
  exact (mul_le_mul_of_nonneg_left (add_le_add i' o') (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

end FiniteLift
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
