/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleModesCore
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Choose.Central

/-!
# Zonal harmonics

The zonal harmonic of degree `L` about the `z`-axis, written explicitly as
`Z_L = Σ_n c_n (x² + y²)^n z^(L − 2n)` with `c_0 = 1` and
`4 (n+1)² c_(n+1) = −(L − 2n)(L − 2n − 1) c_n` (`zc`, `zonal`). Results:

* `zc_eq_zero`, `zc_ne_zero`: `c_n ≠ 0` exactly for `2n ≤ L`;
* `abs_zc_half_lt_one`: `|c_(L/2)| < 1` for even `L ≥ 2` (it is `± C(L, L/2) / 2^L`), so the
  value of `Z_L` on the equator differs from its value `1` at the pole;
* `zonalG_ode`, `eq_zero_of_ode`: `G(u) = Σ c_n uⁿ` solves
  `4u(1+u) G'' + (4 − (4L−6)u) G' + L(L−1) G = 0`, and a polynomial solving such an equation with
  a double root at a regular point vanishes;
* `eq_C_mul_zonal`: **every real harmonic homogeneous polynomial of degree `L` with `rotOp = 0`
  is `c Z_L`** (from the pole-jet recursion `PoleJet.harm_rec` and `PoleJet.eq_zero_of_J`);
* `eval_zonal_pole`, `eval_zonal_equator`, `eval_zonal_sign`: values at `e_z`, at `e_x`, and
  under the sign changes of the coordinates;
* `zonal_no_singular_zero`: `Z_L` has no critical zero off the origin.

Used for the parallel-generator theorem of the exterior-rigidity paper (Proposition [parallel]).
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Zonal

/-! ## The coefficients -/

/-- The coefficients `c_n` of the zonal harmonic of degree `L`. -/
def zc (L : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -(zc L n) * (((L : ℝ) - 2 * n) * ((L : ℝ) - 2 * n - 1)) / (4 * ((n : ℝ) + 1) ^ 2)

theorem zc_zero (L : ℕ) : zc L 0 = 1 := rfl

theorem zc_succ (L n : ℕ) :
    4 * ((n : ℝ) + 1) ^ 2 * zc L (n + 1) =
      -(((L : ℝ) - 2 * n) * ((L : ℝ) - 2 * n - 1)) * zc L n := by
  rw [zc]
  have : (4 * ((n : ℝ) + 1) ^ 2) ≠ 0 := by positivity
  field_simp

theorem zc_eq_zero {L : ℕ} : ∀ {n : ℕ}, L < 2 * n → zc L n = 0
  | 0, h => by omega
  | n + 1, h => by
    rw [zc]
    by_cases hn : L < 2 * n
    · rw [zc_eq_zero hn]; simp
    · have hf : ((L : ℝ) - 2 * n) * ((L : ℝ) - 2 * n - 1) = 0 := by
        rcases (show L = 2 * n ∨ L = 2 * n + 1 by omega) with h' | h'
        · subst h'; push_cast; ring
        · subst h'; push_cast; ring
      rw [hf]; simp

theorem zc_ne_zero {L : ℕ} : ∀ {n : ℕ}, 2 * n ≤ L → zc L n ≠ 0
  | 0, _ => by simp [zc]
  | n + 1, h => by
    rw [zc]
    have h1 : ((L : ℝ) - 2 * n) ≠ 0 := by
      have : (2 * n + 2 : ℝ) ≤ L := by exact_mod_cast h
      linarith
    have h2 : ((L : ℝ) - 2 * n - 1) ≠ 0 := by
      have : (2 * n + 2 : ℝ) ≤ L := by exact_mod_cast h
      linarith
    have h3 := zc_ne_zero (L := L) (n := n) (by omega)
    have : (4 * ((n : ℝ) + 1) ^ 2) ≠ 0 := by positivity
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3) (mul_ne_zero h1 h2)) this

/-- **Closed form**: `c_n · 4ⁿ (n!)² (L − 2n)! = (−1)ⁿ L!` for `2n ≤ L`. -/
theorem zc_closed {L : ℕ} : ∀ {n : ℕ}, 2 * n ≤ L →
    zc L n * (4 ^ n * (n.factorial : ℝ) ^ 2 * ((L - 2 * n).factorial : ℝ)) =
      (-1) ^ n * (L.factorial : ℝ)
  | 0, _ => by simp [zc]
  | n + 1, h => by
    have ih := zc_closed (L := L) (n := n) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, L - 2 * n = k + 2 := ⟨L - 2 * n - 2, by omega⟩
    have hk' : L - 2 * (n + 1) = k := by omega
    rw [hk, Nat.factorial_succ, Nat.factorial_succ] at ih
    rw [hk', Nat.factorial_succ]
    have hL : (L : ℝ) = 2 * n + k + 2 := by
      have : L = 2 * n + k + 2 := by omega
      exact_mod_cast this
    have hs := zc_succ L n
    rw [hL] at hs
    have hs' : zc L (n + 1) * (4 * ((n : ℝ) + 1) ^ 2) =
        -(((k : ℝ) + 2) * ((k : ℝ) + 1)) * zc L n := by
      linear_combination hs
    push_cast at ih ⊢
    linear_combination (4 ^ n * (n.factorial : ℝ) ^ 2 * (k.factorial : ℝ)) * hs' - ih

/-- **The equatorial coefficient is smaller than the polar one**: `|c_M| < 1` for `L = 2M`,
`M ≥ 1` (it is `± C(2M, M) / 4^M`). -/
theorem abs_zc_half_lt_one {M : ℕ} (hM : M ≠ 0) : |zc (2 * M) M| < 1 := by
  have h := zc_closed (L := 2 * M) (n := M) le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at h
  have hpos : (0 : ℝ) < 4 ^ M * (M.factorial : ℝ) ^ 2 := by positivity
  have hc : zc (2 * M) M =
      (-1) ^ M * ((2 * M).factorial : ℝ) / (4 ^ M * (M.factorial : ℝ) ^ 2) := by
    rw [eq_div_iff hpos.ne']; exact h
  have hcb : ((2 * M).factorial : ℝ) = (Nat.centralBinom M : ℝ) * (M.factorial : ℝ) ^ 2 := by
    have := Nat.succ_mul_centralBinom_succ M
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h2 := Nat.choose_mul_factorial_mul_factorial (show M ≤ 2 * M by omega)
    rw [show 2 * M - M = M by omega] at h2
    rw [← h2]; push_cast; ring
  rw [hc, hcb, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hpos, abs_of_nonneg (by positivity), div_lt_one hpos]
  have hlt : (Nat.centralBinom M : ℝ) < 4 ^ M := by exact_mod_cast Nat.centralBinom_lt_four_pow hM
  have hf : (0 : ℝ) < (M.factorial : ℝ) ^ 2 := by positivity
  nlinarith

/-! ## The one-variable polynomial and its differential equation -/

open Polynomial in
/-- `G(u) = Σ c_n uⁿ`. -/
def zonalG (L : ℕ) : ℝ[X] := ∑ n ∈ Finset.range (L + 1), Polynomial.C (zc L n) * Polynomial.X ^ n

open Polynomial in
theorem coeff_zonalG (L m : ℕ) : (zonalG L).coeff m = zc L m := by
  rw [zonalG, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hm : m ≤ L
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (fun h => by
      simp at h; omega)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp at hb; simp [show m ≠ b by omega]), zc_eq_zero (by omega)]

open Polynomial in
/-- **The differential equation of `G`.** -/
theorem zonalG_ode (L : ℕ) :
    4 * X * (1 + X) * derivative (derivative (zonalG L)) +
      (4 - Polynomial.C (4 * (L : ℝ) - 6) * X) * derivative (zonalG L) +
      Polynomial.C ((L : ℝ) * ((L : ℝ) - 1)) * zonalG L = 0 := by
  ext m
  have hs := zc_succ L m
  have e : (4 * X * (1 + X) * derivative (derivative (zonalG L)) +
      (4 - Polynomial.C (4 * (L : ℝ) - 6) * X) * derivative (zonalG L) +
      Polynomial.C ((L : ℝ) * ((L : ℝ) - 1)) * zonalG L : ℝ[X]) =
      4 * (X * derivative (derivative (zonalG L))) +
      4 * (X * (X * derivative (derivative (zonalG L)))) + 4 * derivative (zonalG L) -
      Polynomial.C (4 * (L : ℝ) - 6) * (X * derivative (zonalG L)) +
      Polynomial.C ((L : ℝ) * ((L : ℝ) - 1)) * zonalG L := by ring
  rw [e]
  rcases m with _ | m
  · simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_C_mul, coeff_X_mul_zero,
      coeff_derivative, coeff_zonalG, coeff_zero]
    simp only [CharP.cast_eq_zero] at hs ⊢
    linear_combination hs
  · rcases m with _ | m
    · simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_C_mul, coeff_X_mul,
        coeff_X_mul_zero, coeff_derivative, coeff_zonalG, coeff_zero]
      push_cast at hs ⊢
      linear_combination hs
    · simp only [coeff_add, coeff_sub, coeff_ofNat_mul, coeff_C_mul, coeff_X_mul,
        coeff_derivative, coeff_zonalG, coeff_zero]
      push_cast at hs ⊢
      linear_combination hs

open Polynomial in
/-- **Uniqueness for a second-order equation at a regular point**: a polynomial solving
`A φ'' + B φ' + C φ = 0` with `φ(u₀) = φ'(u₀) = 0` and `A(u₀) ≠ 0` vanishes. -/
theorem eq_zero_of_ode {A B Cc φ : ℝ[X]}
    (h : A * derivative (derivative φ) + B * derivative φ + Cc * φ = 0) {u₀ : ℝ}
    (hA : A.eval u₀ ≠ 0) (h0 : φ.eval u₀ = 0) (h1 : (derivative φ).eval u₀ = 0) : φ = 0 := by
  by_contra hφ
  have hm : 1 < φ.rootMultiplicity u₀ := (one_lt_rootMultiplicity_iff_isRoot hφ).2 ⟨h0, h1⟩
  obtain ⟨k, hk⟩ : ∃ k, φ.rootMultiplicity u₀ = k + 2 := ⟨_, (Nat.sub_add_cancel hm).symm⟩
  set g := φ /ₘ (X - Polynomial.C u₀) ^ φ.rootMultiplicity u₀ with hg
  have hφg : φ = (X - Polynomial.C u₀) ^ (k + 2) * g := by
    rw [← hk]; exact (pow_mul_divByMonic_rootMultiplicity_eq φ u₀).symm
  have hg0 : g.eval u₀ ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero u₀ hφ
  set Y : ℝ[X] := X - Polynomial.C u₀
  have hY : derivative Y = 1 := by simp [Y]
  have d1 : derivative φ = Y ^ (k + 1) * (((k : ℝ[X]) + 2) * g + Y * derivative g) := by
    rw [hφg, derivative_mul, derivative_pow, hY]
    simp only [Polynomial.C_eq_natCast, mul_one]
    push_cast; ring
  have d2 : derivative (derivative φ) = Y ^ k * (((k : ℝ[X]) + 2) * ((k : ℝ[X]) + 1) * g +
      Y * (2 * ((k : ℝ[X]) + 2) * derivative g + Y * derivative (derivative g))) := by
    rw [d1]
    simp only [derivative_mul, derivative_add, derivative_pow, hY, derivative_natCast,
      derivative_ofNat, Polynomial.C_eq_natCast, Nat.add_sub_cancel, mul_one, zero_mul, zero_add]
    push_cast; ring
  have hW : Y ^ k * (A * (((k : ℝ[X]) + 2) * ((k : ℝ[X]) + 1) * g +
      Y * (2 * ((k : ℝ[X]) + 2) * derivative g + Y * derivative (derivative g))) +
      Y * (B * (((k : ℝ[X]) + 2) * g + Y * derivative g)) + Y * Y * (Cc * g)) = 0 := by
    rw [← h, d2, d1, hφg]; ring
  have hYk : Y ^ k ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero u₀)
  have hW' := (mul_eq_zero.mp hW).resolve_left hYk
  have hev := congrArg (Polynomial.eval u₀) hW'
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_zero, eval_natCast, eval_ofNat, eval_one, mul_zero, Y] at hev
  have hk1 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by positivity
  exact hg0 (by
    rcases mul_eq_zero.mp hev with h' | h'
    · exact absurd h' hA
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hk1
      · exact h'')

theorem zonalG_ne_zero (L : ℕ) : zonalG L ≠ 0 := fun h => by
  have := coeff_zonalG L 0
  rw [h, Polynomial.coeff_zero, zc_zero] at this
  exact zero_ne_one this

/-- **`G` has no double root at a positive point.** -/
theorem zonalG_no_double_root (L : ℕ) {u : ℝ} (hu : 0 < u) (h0 : (zonalG L).eval u = 0) :
    (Polynomial.derivative (zonalG L)).eval u ≠ 0 := fun h1 =>
  zonalG_ne_zero L (eq_zero_of_ode (zonalG_ode L) (by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    positivity) h0 h1)

/-! ## The zonal harmonic -/

section Zonal

open MvPolynomial

/-- **The zonal harmonic** `Z_L = Σ_n c_n (x² + y²)^n z^(L − 2n)`. -/
def zonal (L : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ n ∈ Finset.range (L + 1), C (zc L n) * (X 0 ^ 2 + X 1 ^ 2) ^ n * X 2 ^ (L - 2 * n)

theorem eval_zonal (L : ℕ) (y : Fin 3 → ℝ) :
    eval y (zonal L) =
      ∑ n ∈ Finset.range (L + 1), zc L n * (y 0 ^ 2 + y 1 ^ 2) ^ n * y 2 ^ (L - 2 * n) := by
  simp [zonal]

/-- Terms with `2n > L` vanish. -/
theorem zc_mul_eq_zero {L n : ℕ} (h : L < 2 * n) (a : ℝ) : zc L n * a = 0 := by
  rw [zc_eq_zero h, zero_mul]

theorem isHomogeneous_zonal (L : ℕ) : (zonal L).IsHomogeneous L := by
  refine IsHomogeneous.sum _ _ _ fun n _ => ?_
  by_cases hn : 2 * n ≤ L
  · have h2 : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ 0).pow 2).add ((isHomogeneous_X ℝ 1).pow 2)
    have := (((isHomogeneous_C (Fin 3) (zc L n)).mul (h2.pow n)).mul
      ((isHomogeneous_X ℝ 2).pow (L - 2 * n)))
    convert this using 1
    omega
  · rw [zc_eq_zero (by omega), C_0, zero_mul, zero_mul]
    exact isHomogeneous_zero _ _ _

/-- The value at the pole `e_z` is `1`. -/
theorem eval_zonal_pole (L : ℕ) : eval ![0, 0, 1] (zonal L) = 1 := by
  rw [eval_zonal, Finset.sum_eq_single 0 (fun n _ hn => by simp [zero_pow hn]) (by simp)]
  simp [zc]

/-- The value on the equator `e_x`, for `L = 2M`, is `c_M`. -/
theorem eval_zonal_equator (M : ℕ) : eval ![1, 0, 0] (zonal (2 * M)) = zc (2 * M) M := by
  rw [eval_zonal, Finset.sum_eq_single M (fun n _ hn => by
    rcases lt_or_gt_of_ne hn with h | h
    · simp [zero_pow (show 2 * M - 2 * n ≠ 0 by omega)]
    · simp [zc_eq_zero (show 2 * M < 2 * n by omega)]) (by simp; omega)]
  simp

/-- **Sign changes of the coordinates**: `Z_L(ε₀ y₀, ε₁ y₁, ε₂ y₂) = ε₂^L Z_L(y)` for
`εᵢ = ±1`. -/
theorem eval_zonal_sign (L : ℕ) (ε : Fin 3 → ℝ) (hε : ∀ i, ε i ^ 2 = 1) (y : Fin 3 → ℝ) :
    eval (fun i => ε i * y i) (zonal L) = ε 2 ^ L * eval y (zonal L) := by
  rw [eval_zonal, eval_zonal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : 2 * n ≤ L
  · have hp : ε 2 ^ L = ε 2 ^ (L - 2 * n) := by
      rw [show L = (L - 2 * n) + 2 * n by omega, pow_add, pow_mul, hε 2, one_pow, mul_one,
        Nat.add_sub_cancel]
    rw [hp, mul_pow, mul_pow, mul_pow, hε 0, hε 1]
    ring
  · rw [zc_eq_zero (by omega)]; ring

end Zonal

/-! ## Uniqueness -/

section Unique

open MvPolynomial PlasmaLean.Fields.PoleJet

theorem rotOp_map_zonal (L : ℕ) : rotOp (map Complex.ofRealHom (zonal L)) = 0 := by
  have hS : rotOp (X 0 ^ 2 + X 1 ^ 2 : CP) = 0 := by
    simp [rotOp, pderiv_X]; ring
  have h2 : rotOp (X 2 : CP) = 0 := by simp [rotOp, pderiv_X]
  have hpow : ∀ {f : CP}, rotOp f = 0 → ∀ n : ℕ, rotOp (f ^ n) = 0 := by
    intro f hf n
    induction n with
    | zero => simp [rotOp]
    | succ n ih => rw [pow_succ, rotOp_mul, ih, hf]; ring
  simp only [zonal, map_sum, map_mul, map_pow, map_add, map_X, map_C, rotOp_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [rotOp_mul, rotOp_mul, hpow hS, hpow h2]
  simp [rotOp]

theorem J_map_zonal_coeff (L m : ℕ) :
    (J (map Complex.ofRealHom (zonal L))).coeff m = (zc L m : ℂ) := by
  have hS : J (X 0 ^ 2 + X 1 ^ 2 : CP) = Polynomial.X := by
    have h := J_normSq
    simp only [normSq_def, Fin.sum_univ_three, map_add] at h
    have h3 : (aeval jv) (X 2 : CP) = 1 := by simp [jv]
    simp only [map_add, map_pow] at h ⊢
    rw [h3, one_pow] at h
    linear_combination h
  have h2 : J (X 2 : CP) = 1 := by simp [jv]
  simp only [zonal, map_sum, map_mul, map_pow, map_add, map_X, map_C]
  rw [Polynomial.finsetSum_coeff]
  simp only [← map_pow, ← map_add, hS, h2, one_pow, mul_one, MvPolynomial.aeval_C,
    Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hm : m ≤ L
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (fun h => by
      simp at h; omega)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp at hb; simp [show m ≠ b by omega]), zc_eq_zero (by omega)]
    simp

/-- **Every real harmonic homogeneous polynomial of degree `L` without azimuthal dependence is
a multiple of the zonal harmonic**: `G = G(e_z) · Z_L`. -/
theorem eq_C_mul_zonal {L : ℕ} {G : MvPolynomial (Fin 3) ℝ} (hG : G.IsHomogeneous L)
    (hr : rotOp (map Complex.ofRealHom G) = 0) (hl : MvPolynomial.laplacian G = 0) :
    G = C (eval ![0, 0, 1] G) * zonal L := by
  set F : CP := map Complex.ofRealHom G with hF
  have hFh : F.IsHomogeneous L := hG.map _
  have dm : DM (L : ℂ) 0 F := DM.of_hom hFh (by rw [hr]; simp)
  have hlF : MvPolynomial.laplacian F = 0 := by rw [hF, laplacian_map_ofReal, hl, map_zero]
  set g0 := (J F).coeff 0 with hg0
  have hcoef : ∀ m, (J F).coeff m = (zc L m : ℂ) * g0 := by
    intro m
    induction m with
    | zero => simp [zc, hg0]
    | succ m ih =>
      have hr' := harm_rec dm hlF m
      have hz : (4 * ((m : ℂ) + 1) ^ 2) * (zc L (m + 1) : ℂ) =
          -(((L : ℂ) - 2 * m) * ((L : ℂ) - 2 * m - 1)) * (zc L m : ℂ) := by
        exact_mod_cast zc_succ L m
      have hne : (4 * ((m : ℂ) + 1) ^ 2) ≠ 0 := by
        have : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
      apply mul_left_cancel₀ hne
      rw [ih] at hr'
      linear_combination hr' - g0 * hz
  have dmZ : DM (L : ℂ) 0 (map Complex.ofRealHom (zonal L)) :=
    DM.of_hom ((isHomogeneous_zonal L).map _) (by rw [rotOp_map_zonal]; simp)
  have hdiff := DM.sub dm (DM.C_mul g0 dmZ)
  have hJ : J (F - C g0 * map Complex.ofRealHom (zonal L)) = 0 := by
    have hs : J (F - C g0 * map Complex.ofRealHom (zonal L)) =
        J F - J (C g0 * map Complex.ofRealHom (zonal L)) := map_sub (aeval jv) _ _
    rw [hs, J_C]
    ext m
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoef, J_map_zonal_coeff]
    simp [mul_comm]
  have hhom : (F - C g0 * map Complex.ofRealHom (zonal L)).IsHomogeneous L :=
    hFh.sub (by
      have := (isHomogeneous_C (Fin 3) g0).mul ((isHomogeneous_zonal L).map Complex.ofRealHom)
      rwa [zero_add] at this)
  have h0 := eq_zero_of_J L _ 0 hhom (by rw [hdiff.rot]) hJ
  have hFZ : F = C g0 * map Complex.ofRealHom (zonal L) := sub_eq_zero.mp h0
  have hev := congrArg (MvPolynomial.eval (fun i => ((![0, 0, 1] : Fin 3 → ℝ) i : ℂ))) hFZ
  rw [hF, eval_map, map_mul, eval_C, eval_map] at hev
  have e1 : eval₂ Complex.ofRealHom (fun i => ((![0, 0, 1] : Fin 3 → ℝ) i : ℂ)) G =
      ((eval ![0, 0, 1] G : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom (eval₂ (RingHom.id ℝ) _ G)
    rw [eval₂_comp_left]; rfl
  have e2 : eval₂ Complex.ofRealHom (fun i => ((![0, 0, 1] : Fin 3 → ℝ) i : ℂ)) (zonal L) =
      ((eval ![0, 0, 1] (zonal L) : ℝ) : ℂ) := by
    change _ = Complex.ofRealHom (eval₂ (RingHom.id ℝ) _ (zonal L))
    rw [eval₂_comp_left]; rfl
  rw [e1, e2, eval_zonal_pole, Complex.ofReal_one, mul_one] at hev
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [← hF, hFZ, map_mul, map_C, ← hev]
  rfl

end Unique

/-! ## Derivatives, and no singular zeros -/

section Grad

open MvPolynomial

theorem eval_pderiv_zonal_hor (L : ℕ) {i : Fin 3} (hi : i ≠ 2) (y : Fin 3 → ℝ) :
    eval y (pderiv i (zonal L)) = ∑ n ∈ Finset.range (L + 1),
      zc L n * (n * (y 0 ^ 2 + y 1 ^ 2) ^ (n - 1) * (2 * y i)) * y 2 ^ (L - 2 * n) := by
  simp only [zonal, map_sum, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    pderiv_C, map_add, smul_eq_mul, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  fin_cases i <;> simp_all <;> ring

theorem eval_pderiv_zonal_two (L : ℕ) (y : Fin 3 → ℝ) :
    eval y (pderiv 2 (zonal L)) = ∑ n ∈ Finset.range (L + 1),
      zc L n * (y 0 ^ 2 + y 1 ^ 2) ^ n * ((L - 2 * n : ℕ) * y 2 ^ (L - 2 * n - 1)) := by
  simp only [zonal, map_sum, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
    pderiv_C, map_add, smul_eq_mul, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp

theorem nat_mul_pow_pred_mul (n : ℕ) (s : ℝ) : (n : ℝ) * s ^ (n - 1) * s = n * s ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- Off the plane `z = 0`, `Z_L = z^L G(ρ²/z²)`, termwise. -/
theorem zc_term_eq {L n : ℕ} {s t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    zc L n * a * s ^ n * t ^ (L - 2 * n) = t ^ L * (zc L n * a * (s / t ^ 2) ^ n) := by
  by_cases h : 2 * n ≤ L
  · have hL : t ^ L = t ^ (L - 2 * n) * (t ^ 2) ^ n := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hL, div_pow]
    field_simp
  · rw [zc_eq_zero (by omega)]; ring

theorem eval_zonal_eq (L : ℕ) (y : Fin 3 → ℝ) (ht : y 2 ≠ 0) :
    eval y (zonal L) = y 2 ^ L * (zonalG L).eval ((y 0 ^ 2 + y 1 ^ 2) / y 2 ^ 2) := by
  rw [eval_zonal, zonalG, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have := zc_term_eq (L := L) (n := n) (s := y 0 ^ 2 + y 1 ^ 2) ht 1
  simp only [mul_one] at this
  rw [this]
  simp

theorem hor_euler_zonal (L : ℕ) (y : Fin 3 → ℝ) (ht : y 2 ≠ 0) :
    y 0 * eval y (pderiv 0 (zonal L)) + y 1 * eval y (pderiv 1 (zonal L)) =
      2 * y 2 ^ L * (((y 0 ^ 2 + y 1 ^ 2) / y 2 ^ 2) *
        (Polynomial.derivative (zonalG L)).eval ((y 0 ^ 2 + y 1 ^ 2) / y 2 ^ 2)) := by
  rw [eval_pderiv_zonal_hor L (by decide) y, eval_pderiv_zonal_hor L (by decide) y,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, zonalG,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  set s := y 0 ^ 2 + y 1 ^ 2 with hs
  have h1 : y 0 * (zc L n * (n * s ^ (n - 1) * (2 * y 0)) * y 2 ^ (L - 2 * n)) +
      y 1 * (zc L n * (n * s ^ (n - 1) * (2 * y 1)) * y 2 ^ (L - 2 * n)) =
      zc L n * (2 * n) * s ^ n * y 2 ^ (L - 2 * n) := by
    have := nat_mul_pow_pred_mul n s
    rw [hs] at this ⊢
    linear_combination (2 * zc L n * y 2 ^ (L - 2 * n)) * this
  rw [h1, zc_term_eq ht, Polynomial.derivative_C_mul_X_pow]
  simp only [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have := nat_mul_pow_pred_mul n (s / y 2 ^ 2)
  linear_combination (-2 * y 2 ^ L * zc L n) * this

theorem zonalG_eval_zero (L : ℕ) : (zonalG L).eval 0 = 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := L + 1)]
  · rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp [coeff_zonalG, zc]
  · rw [Polynomial.natDegree_lt_iff_degree_lt (zonalG_ne_zero L)]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun n hn => ?_
    refine (Polynomial.degree_C_mul_X_pow_le n _).trans_lt ?_
    exact_mod_cast Finset.mem_range.1 hn

/-- **The zonal harmonic has no singular zeros off the origin.** -/
theorem exists_pderiv_zonal_ne (L : ℕ) {y : Fin 3 → ℝ} (hy : y ≠ 0)
    (h0 : eval y (zonal L) = 0) : ∃ i, eval y (pderiv i (zonal L)) ≠ 0 := by
  by_contra hall
  push Not at hall
  set s := y 0 ^ 2 + y 1 ^ 2 with hs
  by_cases ht : y 2 = 0
  · have hs0 : 0 < s := by
      by_contra hs0
      have h0' : y 0 = 0 ∧ y 1 = 0 := by
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      exact hy (funext fun i => by fin_cases i <;> simp [h0'.1, h0'.2, ht])
    obtain ⟨M, hM | hM⟩ := Nat.even_or_odd' L
    · rw [eval_zonal, Finset.sum_eq_single M] at h0
      · rw [ht, show L - 2 * M = 0 by omega, pow_zero, mul_one] at h0
        exact (mul_ne_zero (zc_ne_zero (by omega)) (pow_ne_zero M hs0.ne')) h0
      · intro n _ hn
        by_cases hn' : L < 2 * n
        · rw [zc_eq_zero hn']; ring
        · rw [ht, zero_pow (by omega), mul_zero]
      · simp; omega
    · have h2 := hall 2
      rw [eval_pderiv_zonal_two, Finset.sum_eq_single M] at h2
      · rw [ht, show L - 2 * M = 1 by omega] at h2
        simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one] at h2
        exact (mul_ne_zero (zc_ne_zero (by omega)) (pow_ne_zero M hs0.ne')) h2
      · intro n _ hn
        by_cases hn' : L < 2 * n
        · rw [zc_eq_zero hn']; ring
        · rw [ht, zero_pow (by omega), mul_zero, mul_zero]
      · simp; omega
  · set u := s / y 2 ^ 2 with hu
    have hG : (zonalG L).eval u = 0 := by
      rw [eval_zonal_eq L y ht] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero L ht)
    have hu0 : u ≠ 0 := fun hu0 => by
      rw [hu0, zonalG_eval_zero] at hG; exact one_ne_zero hG
    have hupos : 0 < u := lt_of_le_of_ne (by positivity) (Ne.symm hu0)
    have he := hor_euler_zonal L y ht
    rw [hall 0, hall 1, mul_zero, mul_zero, add_zero] at he
    have : (Polynomial.derivative (zonalG L)).eval u = 0 := by
      have h2 : (2 * y 2 ^ L * u) * (Polynomial.derivative (zonalG L)).eval u = 0 := by
        rw [← hu] at he; linear_combination -he
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero
        (pow_ne_zero L ht)) hu0)
    exact zonalG_no_double_root L hupos hG this

end Grad

/-! ## Points where the gradient is radial -/

section Radial

open MvPolynomial

theorem eval_euler_zonal (L : ℕ) (u : Fin 3 → ℝ) :
    ∑ i, u i * eval u (pderiv i (zonal L)) = L * eval u (zonal L) := by
  have h := congrArg (eval u) (isHomogeneous_zonal L).sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using h

theorem radial_of {L : ℕ} {u : Fin 3 → ℝ} (j : Fin 3) (hu : ∀ i, i ≠ j → u i = 0)
    (huj : u j ^ 2 = 1) (h : ∀ i, i ≠ j → eval u (pderiv i (zonal L)) = 0) (i : Fin 3) :
    eval u (pderiv i (zonal L)) = L * eval u (zonal L) * u i := by
  have he := eval_euler_zonal L u
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [hu b hb, zero_mul]) (by simp)] at he
  by_cases hij : i = j
  · subst hij
    linear_combination (u i) * he - eval u (pderiv i (zonal L)) * huj
  · rw [h i hij, hu i hij, mul_zero]

theorem hor_eq_zero {L : ℕ} {u : Fin 3 → ℝ} {i : Fin 3} (hi : i ≠ 2) (hu : u i = 0) :
    eval u (pderiv i (zonal L)) = 0 := by
  rw [eval_pderiv_zonal_hor L hi]
  simp [hu]

/-- At the poles `±e_z` the gradient of `Z_L` is radial. -/
theorem radial_pole (L : ℕ) {σ : ℝ} (hσ : σ ^ 2 = 1) (i : Fin 3) :
    eval ![0, 0, σ] (pderiv i (zonal L)) = L * eval ![0, 0, σ] (zonal L) * ![0, 0, σ] i := by
  refine radial_of 2 (fun i hi => by fin_cases i <;> simp_all) (by simpa using hσ)
    (fun i hi => hor_eq_zero hi (by fin_cases i <;> simp_all)) i

/-- At the equator point `e_x` the gradient of `Z_{2M}` is radial. -/
theorem radial_equator (M : ℕ) (i : Fin 3) :
    eval ![1, 0, 0] (pderiv i (zonal (2 * M))) =
      ((2 * M : ℕ) : ℝ) * eval ![1, 0, 0] (zonal (2 * M)) * ![(1 : ℝ), 0, 0] i := by
  refine radial_of 0 (fun i hi => by fin_cases i <;> simp_all) (by simp) (fun i hi => ?_) i
  fin_cases i
  · exact absurd rfl hi
  · exact hor_eq_zero (by decide) (by simp)
  · change eval ![1, 0, 0] (pderiv 2 (zonal (2 * M))) = 0
    rw [eval_pderiv_zonal_two]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : 2 * M - 2 * n = 0
    · simp [hn]
    · have : 2 * M - 2 * n - 1 ≠ 0 := by omega
      simp [zero_pow this]

theorem eval_zonal_neg_pole (L : ℕ) : eval ![0, 0, -1] (zonal L) = (-1) ^ L := by
  have h := eval_zonal_sign L (fun _ => -1) (fun _ => by norm_num) ![0, 0, 1]
  rw [eval_zonal_pole, mul_one] at h
  rw [← h]
  have e : (fun i => -1 * (![0, 0, 1] : Fin 3 → ℝ) i) = ![0, 0, -1] := by
    funext i; fin_cases i <;> simp
  rw [e]

end Radial

end PlasmaLean.Fields.Zonal
