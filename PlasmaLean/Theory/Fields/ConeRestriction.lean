/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.NullConePoly
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Restriction of harmonic polynomials to the complex null cone

Part of Q-40 (N-219), used in note §§11–12 ("no nonzero harmonic homogeneous polynomial is
divisible by `S`", and the binary-form argument).

* `Sc_dvd_of_eval`: a complex polynomial vanishing on the null cone (off the line where
  `x₁² + x₂² = 0`) is divisible by `S = x₀² + x₁² + x₂²`. Proof: division by `S`, monic in `x₀`
  (`finSuccEquiv`); the remainder `A + x₀ B` vanishes at both square roots `x₀ = ±w`.
* `Nc`, `exists_smul_Nc`: the parametrisation `N(t) = (t, (1 − t²)/2, i(1 + t²)/2)` covers that
  part of the cone up to scaling.
* `eq_zero_of_Nc`: **injectivity.** A real harmonic homogeneous polynomial with `H(N(t)) = 0` for
  all `t` is zero (TauCeti's Fischer disjointness `eq_zero_of_laplacian_normSq_mul_eq_zero`).
-/

open MvPolynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

/-- `x₀² + x₁² + x₂²` over `ℂ`. -/
abbrev Sc : MvPolynomial (Fin 3) ℂ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

/-- **Vanishing on the cone gives divisibility by `S`.** A complex polynomial vanishing at the
points of the null cone with `v₁² + v₂² ≠ 0` is divisible by `x₀² + x₁² + x₂²`. -/
theorem Sc_dvd_of_eval {F : MvPolynomial (Fin 3) ℂ}
    (h : ∀ v : Fin 3 → ℂ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 → v 1 ^ 2 + v 2 ^ 2 ≠ 0 →
      eval v F = 0) : Sc ∣ F := by
  set φ := finSuccEquiv ℂ 2 with hφ
  set T : Polynomial (MvPolynomial (Fin 2) ℂ) :=
    Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2) with hT
  have hφS : φ Sc = T := by
    rw [hφ, hT, Sc, map_add, map_add, map_pow, map_pow, map_pow, finSuccEquiv_X_zero,
      show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
      finSuccEquiv_X_succ, finSuccEquiv_X_succ, map_add, map_pow, map_pow, add_assoc]
  have hTm : T.Monic := Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hTd : T.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  set Rm := φ F %ₘ T
  have hRdeg : Rm.degree ≤ 1 := by
    have h1 : T ≠ 1 := fun h1 => by simp [h1] at hTd
    have := Polynomial.natDegree_modByMonic_lt (φ F) hTm h1
    rw [hTd] at this
    exact Polynomial.degree_le_of_natDegree_le (Nat.lt_succ_iff.mp this)
  have hR := Polynomial.eq_X_add_C_of_degree_le_one hRdeg
  set c1 := Rm.coeff 1
  set c0 := Rm.coeff 0
  have hdecomp : φ F = Rm + T * (φ F /ₘ T) := (Polynomial.modByMonic_add_div _ _).symm
  -- evaluation at a point of the cone
  have hev : ∀ (s : Fin 2 → ℂ) (w : ℂ), w ^ 2 + s 0 ^ 2 + s 1 ^ 2 = 0 → s 0 ^ 2 + s 1 ^ 2 ≠ 0 →
      eval s c1 * w + eval s c0 = 0 := by
    intro s w hw hs
    have h1 := h (Fin.cons w s) (by change w ^ 2 + s 0 ^ 2 + s 1 ^ 2 = 0; exact hw)
      (by change s 0 ^ 2 + s 1 ^ 2 ≠ 0; exact hs)
    rw [eval_eq_eval_mv_eval', hdecomp, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.eval_add, Polynomial.eval_mul] at h1
    have hTw : Polynomial.eval w (Polynomial.map (eval s) T) = 0 := by
      simp [hT]; linear_combination hw
    rw [hTw, zero_mul, add_zero, hR] at h1
    simpa using h1
  -- both coefficients vanish
  have hq : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h0
    have := congrArg (eval ![1, 0]) h0
    simp at this
  have hc : ∀ s : Fin 2 → ℂ, s 0 ^ 2 + s 1 ^ 2 ≠ 0 → eval s c1 = 0 ∧ eval s c0 = 0 := by
    intro s hs
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(s 0 ^ 2 + s 1 ^ 2)) two_pos
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hs
      rw [zero_pow two_ne_zero] at hw
      linear_combination hw
    have e1 := hev s w (by rw [hw]; ring) hs
    have e2 := hev s (-w) (by rw [neg_sq, hw]; ring) hs
    have hc1 : eval s c1 = 0 := by
      have : 2 * w * eval s c1 = 0 := by linear_combination e1 - e2
      simpa [hw0] using this
    exact ⟨hc1, by rw [hc1, zero_mul, zero_add] at e1; exact e1⟩
  have hzero : ∀ c : MvPolynomial (Fin 2) ℂ,
      (∀ s : Fin 2 → ℂ, s 0 ^ 2 + s 1 ^ 2 ≠ 0 → eval s c = 0) → c = 0 := by
    intro c hcs
    have : c * (X 0 ^ 2 + X 1 ^ 2) = 0 := by
      apply MvPolynomial.funext
      intro s
      by_cases hs : s 0 ^ 2 + s 1 ^ 2 = 0
      · simp [hs]
      · simp [hcs s hs]
    exact (mul_eq_zero.mp this).resolve_right hq
  have hc1 : c1 = 0 := hzero _ fun s hs => (hc s hs).1
  have hc0 : c0 = 0 := hzero _ fun s hs => (hc s hs).2
  have hRz : Rm = 0 := by rw [hR, hc1, hc0]; simp
  refine ⟨φ.symm (φ F /ₘ T), ?_⟩
  have hfin : φ F = T * (φ F /ₘ T) := by
    conv_lhs => rw [hdecomp, hRz, zero_add]
  apply φ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hφS, ← hfin]

/-- The parametrisation `N(t) = (t, (1 − t²)/2, i(1 + t²)/2)` of the projective null conic. -/
def Nc (t : ℂ) : Fin 3 → ℂ := ![t, (1 - t ^ 2) / 2, Complex.I * (1 + t ^ 2) / 2]

theorem Nc_isotropic (t : ℂ) : Nc t 0 ^ 2 + Nc t 1 ^ 2 + Nc t 2 ^ 2 = 0 := by
  simp only [Nc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 / 4 * Complex.I_sq

/-- Every point of the null cone with `v₁² + v₂² ≠ 0` is a multiple of some `N(t)`. -/
theorem exists_smul_Nc {v : Fin 3 → ℂ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0)
    (hs : v 1 ^ 2 + v 2 ^ 2 ≠ 0) : ∃ c t : ℂ, v = c • Nc t := by
  set c := v 1 - Complex.I * v 2 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hs
    have : v 1 = Complex.I * v 2 := by linear_combination h0
    rw [this]; linear_combination v 2 ^ 2 * Complex.I_sq
  have hp : c * (v 1 + Complex.I * v 2) = -(v 0) ^ 2 := by
    rw [hc]; linear_combination hv - v 2 ^ 2 * Complex.I_sq
  set t := v 0 / c with ht
  have hct : c * t = v 0 := by rw [ht]; field_simp
  have hct2 : c * t ^ 2 = -(v 1 + Complex.I * v 2) :=
    mul_left_cancel₀ hc0 (by linear_combination (c * t + v 0) * hct + hp)
  refine ⟨c, t, ?_⟩
  ext i
  fin_cases i <;> simp only [Nc, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · linear_combination -hct
  · linear_combination (1 / 2) * hct2 - (1 / 2) * hc
  · linear_combination (-Complex.I / 2) * hct2 - (Complex.I / 2) * hc + v 2 * Complex.I_sq

/-- A homogeneous complex polynomial vanishing on every `N(t)` is divisible by `S`. -/
theorem Sc_dvd_of_Nc {F : MvPolynomial (Fin 3) ℂ} {L : ℕ} (hF : F.IsHomogeneous L)
    (h : ∀ t : ℂ, eval (Nc t) F = 0) : Sc ∣ F := by
  refine Sc_dvd_of_eval fun v hv hs => ?_
  obtain ⟨c, t, rfl⟩ := exists_smul_Nc hv hs
  rw [hF.eval_smul, h, mul_zero]

theorem laplacian_map_complex (p : Poly) :
    MvPolynomial.laplacian (map (algebraMap ℝ ℂ) p) =
      map (algebraMap ℝ ℂ) (MvPolynomial.laplacian p) := by
  simp [laplacian_apply, pderiv_map]

theorem normSq_complex : normSq (Fin 3) ℂ = Sc := by
  simp [normSq_def, Fin.sum_univ_three]

/-- **Injectivity of the restriction to the null cone.** A real harmonic polynomial,
homogeneous, vanishing at every `N(t)` is zero. -/
theorem eq_zero_of_Nc {H : Poly} {L : ℕ} (hH : H.IsHomogeneous L)
    (hΔ : MvPolynomial.laplacian H = 0) (h : ∀ t : ℂ, aeval (Nc t) H = 0) : H = 0 := by
  set Hc := map (algebraMap ℝ ℂ) H
  have hev : ∀ t, eval (Nc t) Hc = 0 := fun t => by
    rw [eval_map, ← aeval_def]; exact h t
  obtain ⟨Q, hQ⟩ := Sc_dvd_of_Nc (hH.map _) hev
  have hΔc : MvPolynomial.laplacian (normSq (Fin 3) ℂ * Q) = 0 := by
    rw [normSq_complex, ← hQ, laplacian_map_complex, hΔ, map_zero]
  have hQ0 := eq_zero_of_laplacian_normSq_mul_eq_zero hΔc
  have hc : map (algebraMap ℝ ℂ) H = map (algebraMap ℝ ℂ) 0 := by rw [hQ, hQ0, mul_zero, map_zero]
  exact map_injective _ (algebraMap ℝ ℂ).injective hc

end PlasmaLean.Fields.NullCone
