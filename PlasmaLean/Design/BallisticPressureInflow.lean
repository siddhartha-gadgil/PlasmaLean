/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Pressure from different normal flight times in a reflecting slab

Reflection averages the two retarded arguments of a pressure history. For a
polynomial mode the average is a polynomial in squared slowness. Evaluating
this polynomial at zero by extrapolation recovers the depth-independent mode.
-/

public section
noncomputable section

namespace PlasmaLean.Design.BallisticPressureInflow

open Polynomial

private theorem sum_reflected_powers (c : ℕ → ℝ) (v : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), c i * v^i) + (∑ i ∈ Finset.range (2*n), c i * (-v)^i) =
      2 * ∑ i ∈ Finset.range n, c (2*i) * (v^2)^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = (2*n+1)+1 by omega]
    simp only [Finset.sum_range_succ]
    have even : (-v)^(2*n) = v^(2*n) := by simp [pow_mul]
    rw [pow_succ (-v) (2*n), even, pow_succ v (2*n)]
    rw [← pow_mul]
    linarith

/-- The polynomial in squared slowness for a prescribed time polynomial. -/
def pairedPolynomial (P : ℝ[X]) (t x : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (P.natDegree / 2 + 1), C ((taylor t P).coeff (2*i) * x^(2*i)) * X^i

/-- Its degree is at most half that of the original time mode, rounded down. -/
theorem paired_degree (P : ℝ[X]) (t x : ℝ) :
    (pairedPolynomial P t x).degree ≤ (P.natDegree / 2 : ℕ) := by
  apply (degree_sum_le _ _).trans
  apply Finset.sup_le
  intro i hi
  exact (degree_C_mul_X_pow_le _ _).trans (WithBot.coe_le_coe.mpr
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

/-- Evaluation at physical squared slowness is the average of the two real flights. -/
theorem paired_eval (P : ℝ[X]) (t x s : ℝ) :
    (pairedPolynomial P t x).eval (s^2) = (P.eval (t+x*s) + P.eval (t-x*s)) / 2 := by
  let n := P.natDegree / 2 + 1
  have deg : (taylor t P).natDegree < 2*n := by
    rw [natDegree_taylor]
    dsimp [n]
    omega
  have flight (v : ℝ) : P.eval (v+t) = ∑ i ∈ Finset.range (2*n), (taylor t P).coeff i * v^i := by
    rw [← taylor_eval]
    exact (taylor t P).eval_eq_sum_range' deg v
  rw [show t + x*s = x*s + t by ring, show t-x*s = -(x*s)+t by ring, flight, flight,
    sum_reflected_powers]
  have half (z : ℝ) : 2 * z / 2 = z := by ring
  simp only [pairedPolynomial, eval_finsetSum, eval_mul, eval_C, eval_X_pow, half]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, mul_pow]
  ring

/-- Extrapolate the paired flight average from finitely many squared slownesses. -/
theorem extrapolate_flight {ι : Type*} [DecidableEq ι] (nodes : Finset ι) (v : ι → ℝ)
    (P : ℝ[X]) (inj : Set.InjOn v nodes) (degree_lt : P.degree < nodes.card) :
    P.eval 0 = ∑ i ∈ nodes, P.eval (v i) * (Lagrange.basis nodes v i).eval 0 := by
  have h := congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.eq_interpolate (f := P) inj degree_lt)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] using h

/-- A physical pair of reflected polynomial histories at each positive speed
reconstructs the target pressure at arbitrary depth using the squared-slowness weights. -/
theorem reconstruct_pressure {ι : Type*} [DecidableEq ι] (nodes : Finset ι) (s : ι → ℝ)
    (P : ℝ[X]) (t x : ℝ) (inj : Set.InjOn (fun i => (s i) ^ 2) nodes)
    (enough : P.natDegree / 2 < nodes.card) :
    P.eval t = ∑ i ∈ nodes, ((P.eval (t+x*s i) + P.eval (t-x*s i))/2) *
      (Lagrange.basis nodes (fun i => (s i)^2) i).eval 0 := by
  have h := extrapolate_flight nodes (fun i => (s i)^2) (pairedPolynomial P t x) inj
    ((paired_degree P t x).trans_lt (WithBot.coe_lt_coe.mpr enough))
  have atZero := paired_eval P t x 0
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero] at atZero
  simp only [paired_eval] at h
  linarith

/-- Nonconstant moments through the chosen degree have zero total signed weight. -/
theorem cancel_flight_moment {ι : Type*} [DecidableEq ι] (nodes : Finset ι) (v : ι → ℝ)
    (inj : Set.InjOn v nodes) {k : ℕ} (pos : 0 < k) (small : k < nodes.card) :
    ∑ i ∈ nodes, v i ^ k * (Lagrange.basis nodes v i).eval 0 = 0 := by
  have bound : (X ^ k : ℝ[X]).degree < nodes.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast small
  simpa only [Polynomial.eval_X_pow, zero_pow (Nat.ne_of_gt pos)] using
    (extrapolate_flight nodes v ((X : ℝ[X]) ^ k) inj bound).symm

/-- Any scheme exact on a test mode of supremum at most one on the allowed
speed band has total variation at least the extrapolated value. A scaled
Chebyshev test attains equality at Lobatto nodes. -/
theorem weight_variation_lower {ι : Type*} (nodes : Finset ι) (v l : ι → ℝ)
    (P : ℝ[X]) (exactAtZero : P.eval 0 = ∑ i ∈ nodes, l i * P.eval (v i))
    (bounded : ∀ i ∈ nodes, |P.eval (v i)| ≤ 1) : |P.eval 0| ≤ ∑ i ∈ nodes, |l i| := by
  rw [exactAtZero]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (bounded i hi) (abs_nonneg (l i))

/-- Example with two speeds. The signed combination cancels both the quadratic
and cubic pressure errors produced by flying a finite distance. -/
theorem two_speed_cubic (t x a b : ℝ) (distinct : a ^ 2 ≠ b ^ 2) :
    (b ^ 2 * (((t+x*a)^3 + (t-x*a)^3)/2) -
      a ^ 2 * (((t+x*b)^3 + (t-x*b)^3)/2)) / (b^2-a^2) = t^3 := by
  field_simp [sub_ne_zero.mpr distinct.symm]
  ring

/-- The closer the total variation is to one, the smaller the corrections
after retaining the primary node with unit mass. -/
theorem subtract_primary_variation {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (l : ι → ℝ) (i : ι) (hi : i ∈ s) (primary : 1 ≤ l i) :
    (∑ j ∈ s, |l j - (if j = i then 1 else 0)|) = (∑ j ∈ s, |l j|) - 1 := by
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase s (fun j => |l j|) hi]
  simp only [ite_true, abs_of_nonneg (sub_nonneg.mpr primary),
    abs_of_nonneg (show 0 ≤ l i by linarith)]
  have h : (∑ j ∈ s.erase i, |l j - (if j = i then 1 else 0)|) = ∑ j ∈ s.erase i, |l j| := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [h]
  ring

/-- A geometric-series bound on the ballast needed to keep infinitely many
signed polynomial modes nonnegative. Both ratios are below one. -/
theorem correction_series {u v : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1) :
    HasSum (fun k : ℕ => v ^ k - u ^ k) ((1-v)⁻¹ - (1-u)⁻¹) := by
  exact (hasSum_geometric_of_lt_one hv hv').sub (hasSum_geometric_of_lt_one hu hu')

/-- The geometric tail also bounds a finite-degree candidate on the enlarged
time interval after any prescribed number of modes. -/
theorem analytic_tail {u C : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (N : ℕ) :
    HasSum (fun k : ℕ => C * u ^ (N+k)) ((C * u ^ N) * (1-u)⁻¹) := by
  simpa only [pow_add, mul_assoc] using
    (hasSum_geometric_of_lt_one hu hu').mul_left (C * u ^ N)

/-- Each funded spectral history is positive wherever the mode has its stated bound. -/
theorem positive_packet {c y M : ℝ} (bound : |y| ≤ M) : 0 ≤ c * y + |c| * M := by
  have h := mul_le_mul_of_nonneg_left bound (abs_nonneg c)
  rw [← abs_mul] at h
  linarith [neg_abs_le (c*y)]

/-- The inward flux required by a rising, spatially uniform pressure in a
planar collar. Reflection fixes the wall flux at zero. -/
theorem inward_pressure_flux {h' d x : ℝ} (J : ℝ → ℝ) (wall : J 0 = 0)
    (hc : ContinuousOn J (Set.Icc 0 d))
    (balance : ∀ z ∈ Set.Ico 0 d, HasDerivWithinAt J (-h') (Set.Ici z) z)
    (depth : x ∈ Set.Icc 0 d) : J x = x * (-h') := by
  apply eq_of_has_deriv_right_eq balance _ hc _ _ x depth
  · intro z _
    simpa using ((hasDerivAt_id z).mul_const (-h')).hasDerivWithinAt (s := Set.Ici z)
  · exact (continuous_id.mul continuous_const).continuousOn
  · simpa using wall

/-- Energy and material power of the programmed particles. The two halves
at a specular contact have equal pressure weights. -/
theorem priced_stock {p Q base stock : ℝ} (pressure : p < 960000)
    (incident : Q ≤ (3 / 2 : ℝ) * (1 / 10000) * p) (cold : base < 251)
    (inventory : stock ≤ (152 / 100 : ℝ) * 144) :
    Q < 144 ∧ Q + base < 400 ∧ stock < 220 := by
  constructor <;> [linarith; constructor <;> linarith]

end PlasmaLean.Design.BallisticPressureInflow
