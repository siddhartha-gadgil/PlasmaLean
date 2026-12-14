/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RRank
public import PlasmaLean.Theory.Fields.UsualStrong

/-!
# The QA2R field: the usual strong condition and the constants of Proposition [quant]

For the QA2R field `B = field candidate` at `x_* = (1, 0, 1/32)` (exterior-rigidity paper,
§[example]):

* **`no_QA2R_usual_strong_patch`** (Corollary [noqa], the usual strong condition): `B` satisfies
  the usual strong condition (`UsualStrongQS`: `B × u = ∇ψ`, `div u = 0`, `𝓛_u B♭ = 0`) on no
  nonempty open subset of `D_*`. On a ball the condition gives eq. [sq] with `C_s` constant
  (Cartan's formula, `UsualStrongQS.exists_ball_strongQS`), which `no_QA2R_strong_patch` rules out.
* **`rankWeight_interval`**: `17.31970804 < N < 17.31970805`, where `N = Σ_{i<j} |r_i| |r_j|` is
  the constant of Proposition [quant] (`rankWeight`), with rows `r_0, r_1, r_2 = ∇q, ∇p, ∇w`.
* **`rank_div_weight_interval`**: `0.011240269 < |R(B)| / N < 0.01124027`.

The rows are the exact rationals `Mrow` (`gradient_eq_rowQ`), so `|r_i| = √n_i` with `n_i`
rational. The square roots are enclosed by rationals with eighteen decimals, checked by
`kernel_fact`.

On-demand module (it imports `DommaschkQA2RRank`); checked by `scripts/check_axioms_heavy.lean`.
-/

open scoped RealInnerProductSpace
open Metric

public section
noncomputable section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields PlasmaLean.Fields.CylAlgebra PlasmaLean.Fields.RankJet
open PlasmaLean.Fields.QSRank PlasmaLean.Fields.QSLinear PlasmaLean.Vacuum WithLp

/-! ## The usual strong condition -/

/-- **Corollary [noqa] (paper), the usual strong condition**: the QA2R field satisfies the usual
strong quasisymmetry condition on no nonempty open subset of `D_*`. -/
theorem no_QA2R_usual_strong_patch {T : Set Space} {u : Space → Space} {ψ : Space → ℝ}
    (hTD : T ⊆ CylAlgebra.domain) (hT : IsOpen T) (hne : T.Nonempty) :
    ¬ UsualStrongQS (field candidate) u ψ T := by
  intro h
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hrT, hs⟩ := h.exists_ball_strongQS (field_vacuum candidate) hTD hT hx₀
  exact no_QA2R_strong_patch (hrT.trans hTD) isOpen_ball ⟨x₀, mem_ball_self hr⟩ hs

/-! ## The constants of Proposition [quant] at `x_*` -/

/-- `n_k = |r_k|²` (rational). -/
@[expose] def nsq (k : Fin 3) : ℚ := Mrow k 0 ^ 2 + Mrow k 1 ^ 2 + Mrow k 2 ^ 2

/-- Lower enclosures of `√n_k`. -/
@[expose] def sLo (k : Fin 3) : ℚ :=
  ![2386643493503402705, 775754334491842657, 4891307117835832822] k / 10 ^ 18

/-- Upper enclosures of `√n_k`. -/
@[expose] def sHi (k : Fin 3) : ℚ :=
  ![2386643493503402706, 775754334491842658, 4891307117835832823] k / 10 ^ 18

theorem sqrt_check : ∀ k : Fin 3, sLo k ^ 2 < nsq k ∧ nsq k < sHi k ^ 2 := by
  kernel_fact

theorem sLo_nonneg : ∀ k : Fin 3, 0 ≤ sLo k := by
  kernel_fact

theorem sHi_pos : ∀ k : Fin 3, 0 < sHi k := by
  kernel_fact

theorem weight_check :
    (1731970804 / 100000000 : ℚ) < sLo 1 * sLo 2 + sLo 2 * sLo 0 + sLo 0 * sLo 1 ∧
      sHi 1 * sHi 2 + sHi 2 * sHi 0 + sHi 0 * sHi 1 < 1731970805 / 100000000 := by
  kernel_fact

theorem ratio_check :
    (11240269 / 1000000000 : ℚ) * (sHi 1 * sHi 2 + sHi 2 * sHi 0 + sHi 0 * sHi 1) <
      194678178521 / 1000000000000 ∧
    (194678178522 / 1000000000000 : ℚ) <
      1124027 / 100000000 * (sLo 1 * sLo 2 + sLo 2 * sLo 0 + sLo 0 * sLo 1) := by
  kernel_fact

theorem norm_toLp_three (a b c : ℝ) : ‖(toLp 2 ![a, b, c] : Space)‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The norms of the rows are enclosed: `sLo k < |r_k| < sHi k`. -/
theorem row_norm_bounds (k : Fin 3) :
    ((sLo k : ℚ) : ℝ) < √(nsq k : ℝ) ∧ √(nsq k : ℝ) < ((sHi k : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt_check k
  have h1' : ((sLo k : ℚ) : ℝ) ^ 2 < (nsq k : ℝ) := by exact_mod_cast h1
  have h2' : (nsq k : ℝ) < ((sHi k : ℚ) : ℝ) ^ 2 := by exact_mod_cast h2
  have h0 : (0 : ℝ) ≤ ((sLo k : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg k
  constructor
  · exact Real.lt_sqrt h0 |>.mpr h1'
  · have hp : (0 : ℝ) < ((sHi k : ℚ) : ℝ) := by exact_mod_cast sHi_pos k
    exact (Real.sqrt_lt' hp).mpr h2'

/-- `N = √n_1 √n_2 + √n_2 √n_0 + √n_0 √n_1`. -/
theorem rankWeight_xstar : rankWeight (field candidate) xstar =
    √(nsq 1 : ℝ) * √(nsq 2 : ℝ) + √(nsq 2 : ℝ) * √(nsq 0 : ℝ) + √(nsq 0 : ℝ) * √(nsq 1 : ℝ) := by
  obtain ⟨hq, hp, hw⟩ := gradient_eq_rowQ isOpen_domain isJet field_eqOn xstar_mem G_xstar_tab
  have e : ∀ k : Fin 3, ‖(toLp 2 ![(rowQ tab (![qE, pE, wE] k) 0 : ℝ),
      rowQ tab (![qE, pE, wE] k) 1, rowQ tab (![qE, pE, wE] k) 2] : Space)‖ = √(nsq k : ℝ) :=
    fun k => by
      rw [norm_toLp_three]
      simp [nsq, Mrow]
  rw [rankWeight, hq, hp, hw]
  rw [← e 0, ← e 1, ← e 2]
  rfl

/-- **The constant `N` of Proposition [quant] at `x_*`**: `17.31970804 < N < 17.31970805`. -/
theorem rankWeight_interval : (17.31970804 : ℝ) < rankWeight (field candidate) xstar ∧
    rankWeight (field candidate) xstar < 17.31970805 := by
  rw [rankWeight_xstar]
  obtain ⟨l0, u0⟩ := row_norm_bounds 0
  obtain ⟨l1, u1⟩ := row_norm_bounds 1
  obtain ⟨l2, u2⟩ := row_norm_bounds 2
  obtain ⟨w1, w2⟩ := weight_check
  have w1' : ((1731970804 / 100000000 : ℚ) : ℝ) <
      ((sLo 1 : ℚ) : ℝ) * (sLo 2 : ℚ) + (sLo 2 : ℚ) * (sLo 0 : ℚ) + (sLo 0 : ℚ) * (sLo 1 : ℚ) := by
    exact_mod_cast w1
  have w2' : ((sHi 1 : ℚ) : ℝ) * (sHi 2 : ℚ) + (sHi 2 : ℚ) * (sHi 0 : ℚ) +
      (sHi 0 : ℚ) * (sHi 1 : ℚ) < ((1731970805 / 100000000 : ℚ) : ℝ) := by
    exact_mod_cast w2
  have p0 : (0 : ℝ) ≤ ((sLo 0 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 0
  have p1 : (0 : ℝ) ≤ ((sLo 1 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 1
  have p2 : (0 : ℝ) ≤ ((sLo 2 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 2
  norm_num at w1' w2'
  constructor
  · nlinarith [mul_le_mul l1.le l2.le p2 (p1.trans l1.le),
      mul_le_mul l2.le l0.le p0 (p2.trans l2.le), mul_le_mul l0.le l1.le p1 (p0.trans l0.le)]
  · nlinarith [mul_le_mul u1.le u2.le (Real.sqrt_nonneg _) (p1.trans (l1.trans u1).le),
      mul_le_mul u2.le u0.le (Real.sqrt_nonneg _) (p2.trans (l2.trans u2).le),
      mul_le_mul u0.le u1.le (Real.sqrt_nonneg _) (p0.trans (l0.trans u0).le)]

/-- **`|R(B)| / N` at `x_*`**: `0.011240269 < |R(B)(x_*)| / N < 0.01124027`. -/
theorem rank_div_weight_interval :
    (0.011240269 : ℝ) < |rankForm (field candidate) xstar| / rankWeight (field candidate) xstar ∧
      |rankForm (field candidate) xstar| / rankWeight (field candidate) xstar < 0.01124027 := by
  obtain ⟨r1, r2⟩ := rank_interval
  have hR : 0 < rankForm (field candidate) xstar := lt_trans (by norm_num) r1
  rw [abs_of_pos hR]
  have hN := rankWeight_interval
  have hNpos : 0 < rankWeight (field candidate) xstar := lt_trans (by norm_num) hN.1
  rw [rankWeight_xstar] at hN hNpos ⊢
  obtain ⟨l0, u0⟩ := row_norm_bounds 0
  obtain ⟨l1, u1⟩ := row_norm_bounds 1
  obtain ⟨l2, u2⟩ := row_norm_bounds 2
  obtain ⟨c1, c2⟩ := ratio_check
  have p0 : (0 : ℝ) ≤ ((sLo 0 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 0
  have p1 : (0 : ℝ) ≤ ((sLo 1 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 1
  have p2 : (0 : ℝ) ≤ ((sLo 2 : ℚ) : ℝ) := by exact_mod_cast sLo_nonneg 2
  have c1' : ((11240269 / 1000000000 : ℚ) : ℝ) * (((sHi 1 : ℚ) : ℝ) * (sHi 2 : ℚ) +
      (sHi 2 : ℚ) * (sHi 0 : ℚ) + (sHi 0 : ℚ) * (sHi 1 : ℚ)) <
      ((194678178521 / 1000000000000 : ℚ) : ℝ) := by exact_mod_cast c1
  have c2' : ((194678178522 / 1000000000000 : ℚ) : ℝ) < ((1124027 / 100000000 : ℚ) : ℝ) *
      (((sLo 1 : ℚ) : ℝ) * (sLo 2 : ℚ) + (sLo 2 : ℚ) * (sLo 0 : ℚ) +
        (sLo 0 : ℚ) * (sLo 1 : ℚ)) := by
    exact_mod_cast c2
  norm_num at c1' c2'
  have hlo : ((sLo 1 : ℚ) : ℝ) * (sLo 2 : ℚ) + (sLo 2 : ℚ) * (sLo 0 : ℚ) +
      (sLo 0 : ℚ) * (sLo 1 : ℚ) ≤
      √(nsq 1 : ℝ) * √(nsq 2 : ℝ) + √(nsq 2 : ℝ) * √(nsq 0 : ℝ) + √(nsq 0 : ℝ) * √(nsq 1 : ℝ) := by
    nlinarith [mul_le_mul l1.le l2.le p2 (p1.trans l1.le),
      mul_le_mul l2.le l0.le p0 (p2.trans l2.le), mul_le_mul l0.le l1.le p1 (p0.trans l0.le)]
  have hhi : √(nsq 1 : ℝ) * √(nsq 2 : ℝ) + √(nsq 2 : ℝ) * √(nsq 0 : ℝ) +
      √(nsq 0 : ℝ) * √(nsq 1 : ℝ) ≤ ((sHi 1 : ℚ) : ℝ) * (sHi 2 : ℚ) +
      (sHi 2 : ℚ) * (sHi 0 : ℚ) + (sHi 0 : ℚ) * (sHi 1 : ℚ) := by
    nlinarith [mul_le_mul u1.le u2.le (Real.sqrt_nonneg _) (p1.trans (l1.trans u1).le),
      mul_le_mul u2.le u0.le (Real.sqrt_nonneg _) (p2.trans (l2.trans u2).le),
      mul_le_mul u0.le u1.le (Real.sqrt_nonneg _) (p0.trans (l0.trans u0).le)]
  constructor
  · rw [lt_div_iff₀ hNpos]; nlinarith
  · rw [div_lt_iff₀ hNpos]; nlinarith

end PlasmaLean.Design.DommaschkQA2R
