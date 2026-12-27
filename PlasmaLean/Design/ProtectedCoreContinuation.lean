/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Continuation from a protected core

Two analytic field snapshots agreeing on an open core agree on the connected
vessel. Finite Hodge spectra can be separated on the core by their distinct
eigenvalues. The polynomial test gives a quantitative, finite-precision
statement along the physical meridional chords of the wide-core candidate.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ProtectedCoreContinuation

open Set Filter MeasureTheory Polynomial Polynomial.Chebyshev
open scoped Topology

/-- Analytic continuation applies to any finite-dimensional physical vector
readout, including the magnetic field and its curl. -/
theorem protected_field_continuation {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω core : Set E} {z : E} (inside : core ⊆ Ω) (neighborhood : core ∈ 𝓝 z)
    (connected : IsPreconnected Ω) {early late : E → V}
    (a : AnalyticOnNhd ℝ early Ω) (b : AnalyticOnNhd ℝ late Ω) (fixed : EqOn early late core) :
    EqOn early late Ω := by
  apply a.eqOn_of_preconnected_of_eventuallyEq b connected (inside (mem_of_mem_nhds neighborhood))
  filter_upwards [neighborhood] with x hx
  exact fixed hx

/-- If a sum of distinct eigenmodes vanishes on an open set, any polynomial
of their *local* differential operator also vanishes there. Lagrange
projection recovers each coefficient even when the original modes cancel. -/
theorem isolate_spectral_mode {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (modes : Finset ι) (eigenvalue : ι → ℝ) (v : ι → V) (distinct : InjOn eigenvalue modes)
    (locality : ∀ P : ℝ[X], ∑ j ∈ modes, P.eval (eigenvalue j) • v j = 0)
    {i : ι} (hi : i ∈ modes) : v i = 0 := by
  classical
  have h := locality (Lagrange.basis modes eigenvalue i)
  rw [Finset.sum_eq_single_of_mem i hi, Lagrange.eval_basis_self distinct hi, one_smul] at h
  · exact h
  · intro j hj hji
    rw [Lagrange.eval_basis_of_ne hji.symm hj, zero_smul]

/-- Exterior growth from a core measurement on the whole diameter. The
degree refers to the physical chord parameter after scaling by its protected
radius. Orient the chord toward the observed exterior point, so x ≥ 1. -/
theorem chord_growth (P : ℝ[X]) {n : ℕ} {x ε : ℝ} (hx : 1 ≤ x) (tol : 0 < ε)
    (deg : P.degree ≤ n) (core : ∀ t ∈ Icc (-1 : ℝ) 1, |P.eval t| ≤ ε) :
    |P.eval x| ≤ ε * (T ℝ n).eval x := by
  let Q : ℝ[X] := ε⁻¹ • P
  have qdeg : Q.degree ≤ n := (degree_smul_le ε⁻¹ P).trans deg
  have qbound (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : |Q.eval t| ≤ 1 := by
    simp only [Q, eval_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos tol]
    rw [← div_eq_inv_mul, div_le_one tol]
    exact core t ht
  have bound (S : ℝ[X]) (ds : S.degree ≤ n)
      (bs : ∀ t ∈ Icc (-1 : ℝ) 1, |S.eval t| ≤ 1) :
      S.eval x ≤ (T ℝ n).eval x := by
    simpa using eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx ds bs
  have upper := bound Q qdeg qbound
  have lower := bound (-Q) (by simpa using qdeg) (fun t ht => by simpa using qbound t ht)
  rw [eval_neg] at lower
  have qabs := abs_le.mpr (show -(T ℝ n).eval x ≤ Q.eval x ∧ Q.eval x ≤ (T ℝ n).eval x
      from ⟨by linarith, upper⟩)
  simp only [Q, eval_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos tol] at qabs
  rw [← div_eq_inv_mul] at qabs
  simpa [mul_comm] using (div_le_iff₀ tol).mp qabs

/-- Monotonicity beyond the protected diameter permits a single certified
outer-radius bound even when the material radius varies with angle. -/
theorem amplification_mono {n : ℕ} {x y : ℝ} (start : 1 ≤ x) (ordered : x ≤ y) :
    (T ℝ n).eval x ≤ (T ℝ n).eval y := by
  have hy := start.trans ordered
  have compare := (Real.arcosh_le_arcosh (by linarith : 0 < x) (by linarith : 0 < y)).2 ordered
  conv_lhs => rw [← Real.cosh_arcosh start, T_real_cosh]
  conv_rhs => rw [← Real.cosh_arcosh hy, T_real_cosh]
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg start)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg hy))]
  exact mul_le_mul_of_nonneg_left compare (by positivity)

/-- The physical discrepancy can differ from its polynomial fit by η in the
whole vessel. This form integrates against the actual normalized exterior
volume, so no unmeasured point of maximum pressure is required. -/
theorem exterior_budget {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (increment amplification : X → ℝ) (hot ε η : ℝ)
    (integrable : Integrable increment μ) (weights : Integrable amplification μ)
    (bound : ∀ᵐ x ∂μ, hot - increment x ≤ (ε + η) * amplification x + η) :
    hot - ∫ x, increment x ∂μ ≤ (ε + η) * (∫ x, amplification x ∂μ) + η := by
  have h := integral_mono_ae ((integrable_const hot).sub integrable)
    ((weights.const_mul (ε + η)).add (integrable_const η)) bound
  change (∫ x, hot - increment x ∂μ) ≤ (∫ x, (ε + η) * amplification x + η ∂μ) at h
  simpa [integral_sub (integrable_const hot) integrable,
    integral_add (weights.const_mul (ε + η)) (integrable_const η), integral_const_mul] using h

/-- A fit accurate on the whole chord transfers the measured core tolerance
to the exterior, including its uniform approximation error twice. -/
theorem approximate_chord_bound {n : ℕ} (P : ℝ[X]) (g : ℝ → ℝ) {ε η x : ℝ}
    (hx : 1 ≤ x) (room : 0 < ε + η) (degree : P.degree ≤ n)
    (core : ∀ s ∈ Icc (-1 : ℝ) 1, |g s| ≤ ε)
    (fitCore : ∀ s ∈ Icc (-1 : ℝ) 1, |P.eval s - g s| ≤ η)
    (fitOuter : |g x - P.eval x| ≤ η) :
    |g x| ≤ (ε + η) * (T ℝ n).eval x + η := by
  have hc (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : |P.eval s| ≤ ε + η := by
    have tri := abs_add_le (P.eval s - g s) (g s)
    rw [sub_add_cancel] at tri
    linarith [fitCore s hs, core s hs]
  have b := chord_growth P hx room degree hc
  have tri := abs_add_le (g x - P.eval x) (P.eval x)
  rw [sub_add_cancel] at tri
  linarith

/-- The cylindrical area weight has an elementary Chebyshev primitive.
The parameter n gives degree n+3, avoiding the two exceptional low degrees. -/
theorem chord_area_primitive (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ((T ℝ ((n : ℤ) + 5)).eval y / ((n : ℝ) + 5) -
      (T ℝ ((n : ℤ) + 1)).eval y / ((n : ℝ) + 1)) / 4)
      (x * (T ℝ ((n : ℤ) + 3)).eval x) x := by
  let k : ℤ := n
  have d := ((((T ℝ (k + 5)).hasDerivAt x).div_const ((n : ℝ)+5)).sub
    (((T ℝ (k + 1)).hasDerivAt x).div_const ((n : ℝ)+1))).div_const 4
  have u₁ := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U ℝ (k + 2))
  have u₂ := congrArg (Polynomial.eval x) (two_mul_T_eq_U_sub_U ℝ k)
  have t := congrArg (Polynomial.eval x) (T_add_two ℝ (k + 2))
  simp only [eval_mul, eval_ofNat, eval_sub, eval_X, show k + 2 + 2 = k + 4 by omega,
    show k + 2 + 1 = k + 3 by omega] at u₁ u₂ t
  have hU : ((U ℝ (k+4)).eval x - (U ℝ k).eval x)/4 = x * (T ℝ (k+3)).eval x := by
    linarith
  convert d using 1
  simp only [T_derivative_eq_U, eval_mul, Int.cast_add, Int.cast_ofNat,
    show k + 5 - 1 = k + 4 by omega, show k + 1 - 1 = k by omega]
  simp only [eval_add, eval_intCast, eval_ofNat, Int.cast_one, eval_one]
  change x * (T ℝ (k+3)).eval x = (((n:ℝ)+5) * _ / ((n:ℝ)+5) - ((n:ℝ)+1) * _ / ((n:ℝ)+1)) / 4
  rw [← hU]
  field_simp

/-- Integral amplification for the positive circular outer annulus. The
shaped exterior lies between the annuli with the two measured radii. -/
theorem chord_area_integral (n : ℕ) (x : ℝ) :
    (∫ y in (1 : ℝ)..x, y * (T ℝ ((n : ℤ)+3)).eval y) =
      (((T ℝ ((n : ℤ)+5)).eval x - 1) / ((n : ℝ)+5) -
       ((T ℝ ((n : ℤ)+1)).eval x - 1) / ((n : ℝ)+1)) / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => chord_area_primitive n y) (Continuous.intervalIntegrable (by fun_prop) ..)]
  simp only [T_eval_one]
  ring

/-- A linear-time rational recurrence certifies the physical numerical
thresholds without expanding a high-degree polynomial in monomials. -/
def chordPair (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, x)
  | n + 1 =>
    let p := chordPair x n
    (p.2, 2*x*p.2 - p.1)

theorem chordPair_eval (x : ℚ) (n : ℕ) :
    (↑(chordPair x n).1 : ℝ) = (T ℝ n).eval (x : ℝ) ∧
    (↑(chordPair x n).2 : ℝ) = (T ℝ ((n : ℤ)+1)).eval (x : ℝ) := by
  induction n with
  | zero => simp [chordPair]
  | succ n ih =>
    constructor
    · simpa [chordPair] using ih.2
    · simp only [chordPair, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, ih.1, ih.2, Nat.cast_succ]
      rw [show (n : ℤ) + 1 + 1 = n + 2 by omega, T_add_two]
      simp

/-- An upper bound on the exterior area mean of T_d for degree d ≥ 3. -/
def wideMean (d : ℕ) : ℚ :=
  let ρ : ℚ := 0.95
  let a : ℚ := 0.99966
  let b : ℚ := 1.00034
  let x := b/ρ
  ρ^2 / (2*(a^2 - ρ^2)) *
    (((chordPair x (d+2)).1 - 1) / (d+2) - ((chordPair x (d-2)).1 - 1) / ((d:ℚ)-2))

/-- The rational certificate is exactly the geometric upper bound obtained
by integrating the polynomial against the cylindrical area measure. -/
theorem wide_mean_integral (n : ℕ) :
    (2 * (0.95:ℝ)^2 / (0.99966^2 - 0.95^2)) *
      (∫ x in (1:ℝ)..(1.00034/0.95), x * (T ℝ ((n:ℤ)+3)).eval x) =
        (wideMean (n+3) : ℝ) := by
  rw [chord_area_integral]
  unfold wideMean
  simp only [show n + 3 + 2 = n + 5 by omega, show n + 3 - 2 = n + 1 by omega]
  push_cast
  rw [(chordPair_eval _ _).1, (chordPair_eval _ _).1]
  push_cast
  norm_num
  ring

/-- The signed extremal radial profile realizes the exterior mean demand
when normalized by the actual mean of the Chebyshev weight. -/
theorem extremal_pressure_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (weight : X → ℝ) (hot missing : ℝ)
    (integrable : Integrable weight μ) (positive : 0 < ∫ x, weight x ∂μ) :
    (∫ x, hot - (missing / (∫ y, weight y ∂μ)) * weight x ∂μ) = hot - missing := by
  rw [integral_sub (integrable_const hot) (integrable.const_mul _), integral_const_mul]
  simp [positive.ne']

/-- These rigorous upper bounds certify exclusions at one per cent of the
observed pressure rise, at 100 Pa and at 1 Pa of core-increment error. -/
theorem wide_mean_thresholds :
    wideMean 8 < 3.51 ∧ wideMean 16 < 28.77 ∧ wideMean 20 < 88.18 ∧
    wideMean 29 < 1593.35 ∧ wideMean 45 < 159335 := by
  decide +kernel

/-- Exact material tracking pins a root outside the protected diameter.
Factoring this root suppresses the allowable pressure change throughout the
last layer even when a separate polynomial is chosen for every chord. -/
theorem wall_pinned_growth (P : ℝ[X]) {n : ℕ} {x c ε : ℝ}
    (hc : 1 < c) (hx : x ∈ Icc 1 c) (tol : 0 < ε)
    (degree : P.natDegree ≤ n + 1) (wall : P.eval c = 0)
    (core : ∀ y ∈ Icc (-1 : ℝ) 1, |P.eval y| ≤ ε) :
    |P.eval x| ≤ ε * ((c-x)/(c-1)) * (T ℝ n).eval x := by
  obtain ⟨Q, eqn⟩ := dvd_iff_isRoot.mpr (show P.IsRoot c from wall)
  have den : 0 < c-1 := by linarith
  by_cases zero : Q = 0
  · have nonneg := (one_le_eval_T_real (n:ℤ) hx.1)
    simp only [eqn, zero, mul_zero, eval_zero, abs_zero]
    exact mul_nonneg (mul_nonneg tol.le (div_nonneg (sub_nonneg.mpr hx.2) den.le)) (by linarith)
  have dg : Q.natDegree ≤ n := by
    rw [eqn, natDegree_mul (X_sub_C_ne_zero c) zero, natDegree_X_sub_C] at degree
    omega
  have small (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : |Q.eval y| ≤ ε / (c-1) := by
    apply (le_div_iff₀ den).mpr
    have h := core y hy
    rw [eqn, eval_mul, eval_sub, eval_X, eval_C, abs_mul,
      abs_of_nonpos (by linarith [hy.2] : y-c ≤ 0)] at h
    calc
      |Q.eval y| * (c-1) ≤ |Q.eval y| * (-(y-c)) :=
        mul_le_mul_of_nonneg_left (by linarith [hy.2]) (abs_nonneg _)
      _ ≤ ε := by linarith [mul_comm (-(y-c)) |Q.eval y|]
  have grow := chord_growth Q hx.1 (div_pos tol den) (degree_le_of_natDegree_le dg) small
  rw [eqn, eval_mul, eval_sub, eval_X, eval_C, abs_mul, abs_of_nonpos (sub_nonpos.mpr hx.2)]
  calc
    -(x-c) * |Q.eval x| ≤ -(x-c) * (ε / (c-1) * (T ℝ n).eval x) :=
      mul_le_mul_of_nonneg_left grow (by linarith [hx.2])
    _ = _ := by ring

/-- A common larger material radius bounds the geometric suppression
factor on every ray. -/
theorem wall_fraction_mono {x c C : ℝ} (one : 1 ≤ x) (hc : 1 < c) (hC : c ≤ C) :
    (c - x)/(c-1) ≤ (C-x)/(C-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr one)]

/-- Upper bound on the annular mean when the trace is pinned at the
material. The neighboring indices come from 2 x T_n = T_(n+1) + T_(n-1).
This recurrence uses degrees at least five. -/
def pinnedMean (d : ℕ) : ℚ :=
  let limit : ℚ := 1.00034 / 0.95
  (limit * wideMean (d-1) - (wideMean d + wideMean (d-2))/2)/(limit-1)

theorem pinned_mean_thresholds :
    pinnedMean 8 < 1.05 ∧ pinnedMean 16 < 5.78 ∧ pinnedMean 27 < 100 ∧
      pinnedMean 37 < 1593.35 ∧ pinnedMean 53 < 159335 := by
  decide +kernel

/-- Two endpoint measurements on one diameter identify the two real roots
even when the wall radii at opposite poloidal angles differ. -/
theorem factor_wall_pair (P : ℝ[X]) {c d : ℝ} (separate : -d ≠ c)
    (right : P.eval c = 0) (left : P.eval (-d) = 0) :
    ∃ Q : ℝ[X], P = (X-C c) * ((X-C (-d)) * Q) := by
  obtain ⟨S, hs⟩ := dvd_iff_isRoot.mpr (show P.IsRoot c from right)
  rw [hs, eval_mul, eval_sub, eval_X, eval_C] at left
  obtain ⟨Q, hq⟩ := dvd_iff_isRoot.mpr (show S.IsRoot (-d) from
    (mul_eq_zero.mp left).resolve_left (sub_ne_zero.mpr separate))
  exact ⟨Q, by rw [hs, hq]⟩

/-- Two wall roots give a stronger common bound than one. The normalized
minimum and maximum actual radii are A and B. -/
theorem two_wall_growth (Q : ℝ[X]) {n : ℕ} {x c d A B ε : ℝ}
    (inner : 1 < A) (cRange : c ∈ Icc A B) (dRange : d ∈ Icc A B)
    (obs : x ∈ Icc 1 c) (tol : 0 < ε) (degree : Q.degree ≤ n)
    (core : ∀ s ∈ Icc (-1 : ℝ) 1, |(c - s) * (d + s) * Q.eval s| ≤ ε) :
    |(c - x) * (d + x) * Q.eval x| ≤
      ε * ((B^2-x^2)/(A^2-1)) * (T ℝ n).eval x := by
  have den : 0 < A^2-1 := by nlinarith [sq_nonneg (A-1)]
  have small (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : |Q.eval s| ≤ ε/(A^2-1) := by
    have hs₁ := hs.1
    have hs₂ := hs.2
    have lower : A^2-1 ≤ (c-s)*(d+s) := by
      calc
        A^2-1 ≤ (A-s)*(A+s) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1-s) (by linarith : 0 ≤ 1+s)]
        _ ≤ _ := mul_le_mul (by linarith [cRange.1]) (by linarith [dRange.1])
          (by linarith) (by linarith [cRange.1])
    have h := core s hs
    rw [abs_mul, abs_of_nonneg (den.le.trans lower)] at h
    exact (le_div_iff₀ den).mpr ((mul_le_mul_of_nonneg_left lower (abs_nonneg _)).trans
      (by simpa [mul_comm] using h))
  have grow := chord_growth Q obs.1 (div_pos tol den) degree small
  have left : 0 ≤ (c-x)*(d+x) := mul_nonneg (sub_nonneg.mpr obs.2) (by linarith [dRange.1, obs.1])
  have upper : (c-x)*(d+x) ≤ B^2-x^2 := by
    calc
      _ ≤ (B-x)*(B+x) := mul_le_mul (by linarith [cRange.2]) (by linarith [dRange.2])
        (by linarith [dRange.1, obs.1]) (by linarith [cRange.2, obs.2])
      _ = _ := by ring
  rw [abs_mul, abs_of_nonneg left]
  calc
    _ ≤ (B^2-x^2) * (ε/(A^2-1)*(T ℝ n).eval x) := mul_le_mul upper grow
      (abs_nonneg _) (left.trans upper)
    _ = _ := by ring

/-- Integral of the nonnegative two-root envelope on the enclosing annulus.
The recurrence uses d ≥ 7 so each wideMean term has its ordinary primitive. -/
def twoWallMean (d : ℕ) : ℚ :=
  let hi : ℚ := 1.00034 / 0.95
  let lo : ℚ := 0.99966 / 0.95
  ((hi^2 - 1/2) * wideMean (d-2) - (wideMean d + wideMean (d-4))/4)/(lo^2-1)

theorem two_wall_thresholds :
    twoWallMean 28 < 100 ∧ twoWallMean 38 < 1593.35 ∧ twoWallMean 54 < 159335 := by
  decide +kernel

end PlasmaLean.Design.ProtectedCoreContinuation
