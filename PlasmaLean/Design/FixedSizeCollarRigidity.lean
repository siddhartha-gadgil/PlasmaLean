/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GrazingPressureCollar
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Fixed-size rigidity of a common angular wall distribution

At an elliptic point, the top angular pole has a strictly signed azimuthal
average at every order. The lower moments are calibrated by the isotropic
law. Their unique sequence is incompatible with an ordinary transverse
correction, by polynomial density on a compact interval.
-/

public section
noncomputable section

namespace PlasmaLean.Design.FixedSizeCollarRigidity

open Set MeasureTheory ContinuousMap
open scoped Polynomial

/-- The symmetric finite-part moment of a constant angular profile on
the positive half sphere, in the material-normal cosine coordinate. -/
def calibration (n : ℕ) : ℝ := 1 / (1 - 2 * (n : ℝ))

/-- Shifting by one power of the inverse squared pitch gives the ordinary
moments of the negative reference measure, including its sign. -/
theorem shifted_calibration (n : ℕ) :
    calibration (n + 1) = -(1 / (2 * (n : ℝ) + 1)) := by
  unfold calibration
  push_cast
  rw [show 1 - 2 * ((n : ℝ) + 1) = -(2 * (n : ℝ) + 1) by ring, div_neg]

/-- Positive convex normal curvature survives averaging over antipodal
grazing directions for every positive integer power, whatever the field. -/
theorem antipodal_power (curvature magnetic : ℝ) (convex : 0 < curvature) (n : ℕ) :
    0 < (curvature + magnetic) ^ (n + 1) + (curvature - magnetic) ^ (n + 1) := by
  by_cases pos : 0 ≤ magnetic
  · have big : 0 < curvature + magnetic := by linarith
    by_cases other : 0 ≤ curvature - magnetic
    · exact add_pos_of_pos_of_nonneg (pow_pos big _) (pow_nonneg other _)
    · have sizes : |curvature - magnetic| < |curvature + magnetic| := by
        rw [abs_of_neg (lt_of_not_ge other), abs_of_pos big]
        linarith
      have powers := pow_lt_pow_left₀ sizes (abs_nonneg _) (Nat.succ_ne_zero n)
      simp only [← abs_pow, abs_of_pos (pow_pos big _)] at powers
      change |(curvature - magnetic) ^ (n + 1)| < (curvature + magnetic) ^ (n + 1) at powers
      linarith only [powers, neg_abs_le ((curvature - magnetic) ^ (n + 1))]
  · have big : 0 < curvature - magnetic := by linarith
    by_cases other : 0 ≤ curvature + magnetic
    · exact add_pos_of_nonneg_of_pos (pow_nonneg other _) (pow_pos big _)
    · have sizes : |curvature + magnetic| < |curvature - magnetic| := by
        rw [abs_of_neg (lt_of_not_ge other), abs_of_pos big]
        linarith
      have powers := pow_lt_pow_left₀ sizes (abs_nonneg _) (Nat.succ_ne_zero n)
      simp only [← abs_pow, abs_of_pos (pow_pos big _)] at powers
      change |(curvature + magnetic) ^ (n + 1)| < (curvature - magnetic) ^ (n + 1) at powers
      linarith only [powers, neg_abs_le ((curvature + magnetic) ^ (n + 1))]

/-- Differentiating the leading normal pole after the streaming division
raises its order by two. -/
theorem pole_rotation {m : ℕ} {u a : ℝ} (away : u ≠ 0) :
    HasDerivAt (fun t : ℝ => ((u + a * t) ^ (m + 1))⁻¹)
      (-((m + 1 : ℕ) : ℝ) * a / u ^ (m + 2)) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul a |>.const_add u).pow (m + 1))
  have nz : (u + a * 0) ^ (m + 1) ≠ 0 := by simpa using pow_ne_zero (m + 1) away
  apply (h.inv nz).congr_deriv
  change -(_ * (u + a * 0) ^ (m + 1 - 1) * (a * 1)) / ((u + a * 0) ^ (m + 1)) ^ 2 = _
  simp only [mul_zero, add_zero, Nat.add_sub_cancel, mul_one]
  rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]
  field_simp
  ring

/-- Every successive physical jet has a nonzero diagonal coefficient and an
isotropic calibration for the very same field. This determines all moments. -/
theorem triangular_calibration (m : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (diagonal : ∀ n, c (n + 1) (n + 1) ≠ 0)
    (physical : ∀ n, ∑ j ∈ Finset.range (n + 2), c (n + 1) j * m j = 0)
    (isotropic : ∀ n, ∑ j ∈ Finset.range (n + 2), c (n + 1) j * calibration j = 0) :
    ∀ n, m n = m 0 * calibration n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [calibration]
    | succ n =>
      have p := physical n
      have q := isotropic n
      rw [Finset.sum_range_succ] at p q
      have lower : (∑ j ∈ Finset.range (n + 1), c (n + 1) j * m j) =
          m 0 * ∑ j ∈ Finset.range (n + 1), c (n + 1) j * calibration j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih j (Finset.mem_range.mp hj)]
        ring
      rw [lower] at p
      have z : c (n + 1) (n + 1) * (m (n + 1) - m 0 * calibration (n + 1)) = 0 := by
        linear_combination p - m 0 * q
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (diagonal n))

/-- Real continuous tests on the compact interval containing both weighted
moment measures. -/
abbrev Tests (R : ℝ) := C(Icc (0 : ℝ) R, ℝ)

/-- Equality on monomial integrals determines bounded signed functionals on
a compact interval. This uses Weierstrass approximation in the uniform norm. -/
theorem compact_moment_ext {R : ℝ} (L G : Tests R →L[ℝ] ℝ)
    (monomials : ∀ n : ℕ, L ((Polynomial.X ^ n).toContinuousMapOn _) =
      G ((Polynomial.X ^ n).toContinuousMapOn _)) : L = G := by
  have polynomials (p : ℝ[X]) : L (p.toContinuousMapOn _) = G (p.toContinuousMapOn _) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : (p + q).toContinuousMapOn (Icc 0 R) =
          p.toContinuousMapOn _ + q.toContinuousMapOn _ := by ext; simp
      rw [e, map_add, map_add, hp, hq]
    | monomial n a =>
      have e : (Polynomial.monomial n a).toContinuousMapOn (Icc 0 R) =
          a • (Polynomial.X ^ n).toContinuousMapOn _ := by ext; simp
      rw [e, map_smul, map_smul, monomials]
  have onPolys : Set.EqOn L G (polynomialFunctions (Icc 0 R)) := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    exact polynomials p
  have closed := onPolys.closure L.continuous G.continuous
  ext f
  exact closed (continuousMap_mem_polynomialFunctions_closure 0 R f)

/-- Clamp only outside the comparison interval; on zero to one this is
the square map s ↦ s² into the enclosing moment interval. -/
def squarePoint (R : ℝ) (large : 1 ≤ R) (s : ℝ) : Icc (0 : ℝ) R :=
  ⟨min R (s ^ 2), le_min (by linarith) (sq_nonneg _), min_le_left _ _⟩

/-- The bounded signed-measure test functional for the pushforward of
uniform measure on zero to one by the square map. -/
def squareReference (R : ℝ) (large : 1 ≤ R) : Tests R →L[ℝ] ℝ := by
  have cont : Continuous (squarePoint R large) := by unfold squarePoint; fun_prop
  let op : Tests R →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in (0 : ℝ)..1, f (squarePoint R large t)
      map_add' := fun f g => intervalIntegral.integral_add
        ((f.continuous.comp cont).intervalIntegrable _ _)
        ((g.continuous.comp cont).intervalIntegrable _ _)
      map_smul' := fun c f => intervalIntegral.integral_const_mul c _ }
  apply op.mkContinuous 1
  intro f
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (fun t _ => f.norm_coe_le_norm (squarePoint R large t))
  simpa [op] using h

/-- These are the positive reference moments complementary to the
finite-part angular sequence. -/
theorem squareReference_monomial {R : ℝ} (large : 1 ≤ R) (n : ℕ) :
    squareReference R large ((Polynomial.X ^ n).toContinuousMapOn _) =
      1 / (2 * (n : ℝ) + 1) := by
  change (∫ t in (0 : ℝ)..1, (Polynomial.X ^ n).eval (min R (t ^ 2))) = _
  have equal : (∫ t in (0 : ℝ)..1, (Polynomial.X ^ n).eval (min R (t ^ 2))) =
      ∫ t in (0 : ℝ)..1, t ^ (2 * n) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have cap : t ^ 2 ≤ R := by
      nlinarith only [large, ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    simp [min_eq_right cap, pow_mul]
  rw [equal, integral_pow]
  simp

/-- A test supported strictly below inverse squared pitch one separates
the square law from every correction at physical pitches. Its exact
reference integral is two thirds. -/
def separator (R : ℝ) : Tests R := ⟨fun x => max (1 - (x : ℝ)) 0, by fun_prop⟩

/-- Explicit separation of the two compact moment ranges. -/
theorem separator_integral {R : ℝ} (large : 1 ≤ R) :
    squareReference R large (separator R) = 2 / 3 := by
  change (∫ t in (0 : ℝ)..1, max (1 - min R (t ^ 2)) 0) = _
  have equal : (∫ t in (0 : ℝ)..1, max (1 - min R (t ^ 2)) 0) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num)] at ht
    have cap : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    change max (1 - min R (t ^ 2)) 0 = 1 - t ^ 2
    rw [min_eq_right (cap.trans large), max_eq_left (sub_nonneg.mpr cap)]
  have sq : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable _ _
  rw [equal, intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ))) sq,
    intervalIntegral.integral_const, integral_pow]
  norm_num

/-- A transverse signed population supported at inverse squared pitch at
least one cannot realize the full calibrated moment sequence unless it is
zero as a measure. The higher threshold R is finite because of the grazing
plateau. -/
theorem no_transverse_functional {R mass : ℝ} (large : 1 ≤ R) (L : Tests R →L[ℝ] ℝ)
    (support : ∀ f : Tests R, (∀ x : Icc (0 : ℝ) R, 1 ≤ (x : ℝ) → f x = 0) → L f = 0)
    (moments : ∀ n : ℕ, L ((Polynomial.X ^ n).toContinuousMapOn _) =
      mass * calibration (n + 1)) : mass = 0 ∧ L = 0 := by
  let G := squareReference R large
  have eq : L = (-mass) • G := by
    apply compact_moment_ext
    intro n
    rw [moments, shifted_calibration, _root_.smul_apply, smul_eq_mul]
    change _ = -mass * squareReference R large _
    rw [squareReference_monomial]
    ring
  have empty := support (separator R) (fun x hx => max_eq_right (sub_nonpos.mpr hx))
  rw [eq, _root_.smul_apply, smul_eq_mul] at empty
  change -mass * squareReference R large (separator R) = 0 at empty
  rw [separator_integral] at empty
  have zero : mass = 0 := by linarith
  exact ⟨zero, by simpa [zero] using eq⟩

/-- The separating polynomial `(1 - x/R)^k` gives a finite detector when
the original angular correction has nonzero mass. Here `z = k/R` and
`H` bounds the absolute mass of its weighted pushforward. -/
theorem finite_order_detector {z M H : ℝ} (order : 1 ≤ z) (bound : 0 ≤ H)
    (momentTest : M ≤ 2 * H * Real.sqrt (2 * z) * Real.exp (-z)) :
    M * Real.exp (z / 2) ≤ 2 * H := by
  have root : Real.sqrt (2 * z) ≤ z / 2 + 1 := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ z / 2 + 1)).mpr
    nlinarith [sq_nonneg (z - 2)]
  have weight := mul_le_mul_of_nonneg_left (root.trans (Real.add_one_le_exp (z / 2)))
    (by positivity : 0 ≤ 2 * H)
  rw [Real.exp_neg, ← div_eq_mul_inv] at momentTest
  have mulTest := (le_div_iff₀ (Real.exp_pos z)).mp momentTest
  have split : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [split, ← mul_assoc] at mulTest
  exact (le_of_mul_le_mul_right (mulTest.trans weight) (Real.exp_pos _))

end PlasmaLean.Design.FixedSizeCollarRigidity
