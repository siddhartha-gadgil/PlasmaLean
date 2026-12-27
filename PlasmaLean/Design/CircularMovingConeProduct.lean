/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeIncrement
public import PlasmaLean.Design.CircularMovingOrbitShiftRate
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Mixed multiplier estimates on boundary windows -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff


variable {U O S : Set Space} {M : ℝ → ShapeCoefficient} {a b n : ℕ}

/-- The matrix mass is measured in L², even though the multiplication
operator itself is defined by bounded coefficients. -/
def matrixMass (U : Set Space) (A : ShapeCoefficient) := ∫ x in U, ‖A x‖^2

private theorem field_sq (v : ShellL2 U) :
    ‖v‖^2 = ∫ x in U, ‖v x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem compress_difference (M : ℝ → ShapeCoefficient) (U : Set Space)
    (h : ℝ) (n : ℕ) (t : ℝ) (v : gradientSpace U) :
    (Δ_[h] ^[n] (compress U M) t) v =
      (gradientSpace U).orthogonalProjectionOnto
        (multiplier U (Δ_[h] ^[n] M t) v.val) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',fwdDiff,sub_apply,ih,map_sub]

/-- Near the interface the field is bounded, away from it the multiplier
is bounded. Each term uses one L² and one uniform estimate. -/
theorem compress_split (mu : MeasurableSet U) (M : ℝ → ShapeCoefficient)
    (h : ℝ) (n : ℕ) (t : ℝ) (v : gradientSpace U) {C D : ℝ}
    (im : IntegrableOn (fun x => ‖(Δ_[h] ^[n] M t) x‖^2) U)
    (near : ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖v.val x‖ ≤ C)
    (away : ∀ x ∈ U \ O, ‖(Δ_[h] ^[n] M t) x‖ ≤ D) :
    ‖(Δ_[h] ^[n] (compress U M) t) v‖^2 ≤
      C^2 * matrixMass U (Δ_[h] ^[n] M t) + D^2 * ‖v‖^2 := by
  rw [compress_difference]
  let A := Δ_[h] ^[n] M t
  refine (pow_le_pow_left₀ (norm_nonneg _)
    ((gradientSpace U).norm_orthogonalProjectionOnto_apply_le _) 2).trans ?_
  change ‖multiplier U A v.val‖^2 ≤ C^2 * matrixMass U A + D^2 * ‖v.val‖^2
  have sqi (z : ShellL2 U) : IntegrableOn (fun x => ‖z x‖^2) U := by
    simp only [sq]
    exact (Lp.memLp z).norm.integrable_mul (Lp.memLp z).norm
  rw [field_sq,field_sq,matrixMass,← integral_const_mul,← integral_const_mul,
    ← integral_add (im.const_mul _) ((sqi v.val).const_mul _)]
  apply integral_mono_ae (sqi _) ((im.const_mul _).add ((sqi v.val).const_mul _))
  filter_upwards [near,ae_restrict_mem mu,multiplier_apply A v.val] with x cx ux ex
  rw [ex]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((A x).le_opNorm (v.val x)) 2).trans ?_
  rw [mul_pow,Pi.add_apply]
  by_cases hx : x ∈ O
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (cx hx) 2) (sq_nonneg _)
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (away x ⟨ux,hx⟩) 2) (sq_nonneg _))


/-- Away from the surface only ordinary uniform bounds are needed. -/
structure CollarMatrix (U S : Set Space) (M : ℝ → ShapeCoefficient) (a : ℕ) : Prop where
  finite : ∀ᶠ j in atTop, IntegrableOn (fun x => ‖(Δ_[dyStep j] ^[a] M 0) x‖^2) U
  away : ∀ O : Set Space, IsOpen O → S ⊆ O →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ x ∈ U \ O,
      ‖(Δ_[dyStep j] ^[a] M 0) x‖ ≤ C * dyStep j^a

/-- Bounds on a sequence of low-order differences near a fixed compact face. -/
def CollarRate (U S : Set Space) (z : ℕ → gradientSpace U) (b : ℕ) :=
  ∃ O : Set Space, IsOpen O ∧ S ⊆ O ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖(z j).val x‖ ≤ C * dyStep j^b

private theorem rate_of_sq {z : ℕ → gradientSpace U} {B : ℝ}
    (pB : 0 ≤ B) (h : ∀ᶠ j in atTop, ‖z j‖^2 ≤ B * (dyStep j^n)^2) :
    StepRate n z := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let y (j : ℕ) := ‖z j‖ / dyStep j ^ n
  let L := ∑ j ∈ Finset.range N, y j
  refine ⟨max (√B) L,(sqrt_nonneg _).trans (le_max_left _ _),?_⟩
  intro j
  have p := dyStep_pos j
  rcases lt_or_ge j N with hj|hj
  · rw [← div_le_iff₀ (by positivity)]
    apply le_trans _ (le_max_right _ _)
    exact Finset.single_le_sum (f := y) (fun l _ => div_nonneg (norm_nonneg _)
      (pow_nonneg (dyStep_pos l).le _)) (Finset.mem_range.mpr hj)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt pB]
    exact hN j hj

/-- For high coefficient orders, use the collar bound for the low-order
field and the L² matrix mass on the region. -/
theorem CollarMatrix.mixed (h : CollarMatrix U S M a) (mu : MeasurableSet U)
    {z : ℕ → gradientSpace U} (rate : StepRate b z) (sup : CollarRate U S z b)
    (mass : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j in atTop,
      matrixMass U (Δ_[dyStep j] ^[a] M 0) ≤ B * (dyStep j^a)^2) :
    StepRate (a+b) (fun j => (Δ_[dyStep j] ^[a] (compress U M) 0) (z j)) := by
  obtain ⟨A,pA,bA⟩ := rate
  obtain ⟨O,op,so,C,_,bc⟩ := sup
  obtain ⟨D,_,bd⟩ := h.away O op so
  obtain ⟨B,pB,bB⟩ := mass
  apply rate_of_sq (B := C^2*B + D^2*A^2) (by positivity)
  filter_upwards [bc,bd,bB,h.finite] with j cj dj bj ij
  refine (compress_split mu M _ _ _ _ ij cj dj).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left bj (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bA j) 2)
      (sq_nonneg _))).trans_eq ?_
  rw [pow_add]
  ring

theorem CollarMatrix.endpoint (h : CollarMatrix U S M (n+1)) (mu : MeasurableSet U)
    {z : ℕ → gradientSpace U} (rate : StepRate 0 z) (sup : CollarRate U S z 0)
    (mass : Summable (fun j => ((2:ℝ)^j)^(2*n+1) * matrixMass U (Δ_[dyStep j] ^[n+1] M 0))) :
    SquareSteps n (fun j => (Δ_[dyStep j] ^[n+1] (compress U M) 0) (z j)) := by
  obtain ⟨A,_,bA⟩ := rate
  obtain ⟨O,op,so,C,_,bc⟩ := sup
  obtain ⟨D,_,bd⟩ := h.away O op so
  have err : SquareSteps n (fun j => D*A*dyStep j^(n+1)) := by
    apply SquareSteps.of_power (C := ‖D*A‖)
    intro j
    rw [norm_mul,Real.norm_of_nonneg (pow_pos (dyStep_pos j) _).le]
  unfold SquareSteps at *
  apply ((mass.mul_left (C^2)).add err).of_norm_bounded_eventually_nat
  filter_upwards [bc,bd,h.finite] with j cj dj ij
  simp only [pow_zero,mul_one] at cj bA
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^j)^(2*n+1) *
      ‖(Δ_[dyStep j] ^[n+1] (compress U M) 0) (z j)‖^2),Real.norm_eq_abs,sq_abs]
  have e := compress_split mu M _ _ _ _ ij cj dj
  refine (mul_le_mul_of_nonneg_left (e.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (norm_nonneg _) (bA j) 2) (sq_nonneg _)))) (by positivity)).trans_eq ?_
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
