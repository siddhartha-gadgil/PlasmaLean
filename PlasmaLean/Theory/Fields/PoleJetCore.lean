/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetGrid0A
public import PlasmaLean.Theory.Fields.PoleJetGrid0B
public import PlasmaLean.Theory.Fields.PoleJetGridF
public import PlasmaLean.Theory.Fields.PoleJetArith
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.Int.Even

/-!
# The pole test: only the translation modes survive (the core of note §13–15)

From the grid certificates and the degree bounds, the combinatorial Nullstellensatz
(`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`) makes the three checks of `PoleJetForms`
polynomial identities, so they hold at every integer point. Then **`pole_eq_zero`**: for
`L, j, k ≥ 1`, if both pole coefficients vanish then `j = 1` and `k = 1`.

On-demand module (imports the grid certificates). Part of Q-40 (N-219).
-/

@[expose] public section

namespace PlasmaLean.Fields.PoleJet

open MvPolynomial

/-! ## Assembling the grids -/

theorem grid0 : ∀ L : ℕ, L ≤ 15 → ∀ j : ℕ, j ≤ 7 → ∀ k : ℕ, k ≤ 10 →
    (check (ringOps ℤ) ⟨6, (L : ℤ), (j : ℤ), (k : ℤ)⟩).1 = 0 := by
  have key : ∀ L : ℕ, L ≤ 15 →
      (∀ j : ℕ, j ≤ 3 → ∀ k : ℕ, k ≤ 10 →
        (check (ringOps ℤ) ⟨6, (L : ℤ), (j : ℤ), (k : ℤ)⟩).1 = 0) ∧
      (∀ j : ℕ, j ≤ 3 → ∀ k : ℕ, k ≤ 10 →
        (check (ringOps ℤ) ⟨6, (L : ℤ), ((j + 4 : ℕ) : ℤ), (k : ℤ)⟩).1 = 0) := by
    intro L hL
    interval_cases L
    exacts [⟨grid0_0_lo, grid0_0_hi⟩,
      ⟨grid0_1_lo, grid0_1_hi⟩,
      ⟨grid0_2_lo, grid0_2_hi⟩,
      ⟨grid0_3_lo, grid0_3_hi⟩,
      ⟨grid0_4_lo, grid0_4_hi⟩,
      ⟨grid0_5_lo, grid0_5_hi⟩,
      ⟨grid0_6_lo, grid0_6_hi⟩,
      ⟨grid0_7_lo, grid0_7_hi⟩,
      ⟨grid0_8_lo, grid0_8_hi⟩,
      ⟨grid0_9_lo, grid0_9_hi⟩,
      ⟨grid0_10_lo, grid0_10_hi⟩,
      ⟨grid0_11_lo, grid0_11_hi⟩,
      ⟨grid0_12_lo, grid0_12_hi⟩,
      ⟨grid0_13_lo, grid0_13_hi⟩,
      ⟨grid0_14_lo, grid0_14_hi⟩,
      ⟨grid0_15_lo, grid0_15_hi⟩]
  intro L hL j hj k hk
  rcases le_or_gt j 3 with h3 | h3
  · exact (key L hL).1 j h3 k hk
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 4 := ⟨j - 4, by omega⟩
    exact (key L hL).2 j' (by omega) k hk

theorem gridE : ∀ M : ℕ, M ≤ 17 → ∀ k : ℕ, k ≤ 14 →
    (check (ringOps ℤ) ⟨6, (M : ℤ), 0, (k : ℤ)⟩).2.1 = 0 := by
  intro M hM
  interval_cases M
  exacts [gridE_0, gridE_1, gridE_2, gridE_3, gridE_4, gridE_5, gridE_6, gridE_7, gridE_8,
    gridE_9, gridE_10, gridE_11, gridE_12, gridE_13, gridE_14, gridE_15, gridE_16, gridE_17]

theorem gridO : ∀ M : ℕ, M ≤ 17 → ∀ k : ℕ, k ≤ 14 →
    (check (ringOps ℤ) ⟨6, (M : ℤ), 0, (k : ℤ)⟩).2.2 = 0 := by
  intro M hM
  interval_cases M
  exacts [gridO_0, gridO_1, gridO_2, gridO_3, gridO_4, gridO_5, gridO_6, gridO_7, gridO_8,
    gridO_9, gridO_10, gridO_11, gridO_12, gridO_13, gridO_14, gridO_15, gridO_16, gridO_17]

/-! ## From the grids to identities -/

/-- The generic parameters `(X₀, X₁, X₂)`. -/
noncomputable def symPar : Par MP := ⟨6, X 0, X 1, X 2⟩

/-- The degree parameters of the variable `i`. -/
def bdPar (i : Fin 3) : Par (Option ℕ) :=
  ⟨6, some (if i = 0 then 1 else 0), some (if i = 1 then 1 else 0), some (if i = 2 then 1 else 0)⟩

theorem rDeg_X (i j : Fin 3) : RDeg i (X j) (some (if i = j then 1 else 0)) :=
  Or.inr ⟨_, rfl, by rw [degreeOf_X]⟩

theorem rp_deg (i : Fin 3) : RP (RDeg i) symPar (bdPar i) :=
  ⟨rfl, rDeg_X i 0, rDeg_X i 1, rDeg_X i 2⟩

theorem rp_eval (x : Fin 3 → ℤ) :
    RP (fun a b => eval x a = b) symPar (⟨6, x 0, x 1, x 2⟩ : Par ℤ) :=
  ⟨rfl, by simp [symPar], by simp [symPar], by simp [symPar]⟩

/-- A polynomial with degree bounds `n` vanishing on the grid `∏ {0, …, n i}` is zero. -/
theorem eq_zero_of_grid (p : MP) (n : Fin 3 → ℕ) (hdeg : ∀ i, RDeg i p (some (n i)))
    (hgrid : ∀ x : Fin 3 → ℕ, (∀ i, x i ≤ n i) → eval (fun i => (x i : ℤ)) p = 0) : p = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset p
    (fun i => (Finset.range (n i + 1)).image (fun m : ℕ => (m : ℤ))) (fun i => ?_) (fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    rcases hdeg i with h | ⟨m, hm, hle⟩
    · rw [h, degreeOf_zero]; omega
    · cases hm; omega
  · choose m hm using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (m i : ℤ) := funext fun i => (hm i).2.symm
    subst hx'
    exact hgrid m fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hm i).1)

theorem check_bd0 : (check bdOps (bdPar 0)).1 = some 15 ∧ (check bdOps (bdPar 1)).1 = some 7 ∧
    (check bdOps (bdPar 2)).1 = some 10 := by
  kernel_fact

theorem check_bdF : (check bdOps (bdPar 0)).2.1 = some 17 ∧ (check bdOps (bdPar 1)).2.1 = some 0 ∧
    (check bdOps (bdPar 2)).2.1 = some 14 ∧ (check bdOps (bdPar 0)).2.2 = some 17 ∧
    (check bdOps (bdPar 1)).2.2 = some 0 ∧ (check bdOps (bdPar 2)).2.2 = some 14 := by
  kernel_fact

theorem eval_check (x : Fin 3 → ℤ) :
    eval x (check (ringOps MP) symPar).1 = (check (ringOps ℤ) ⟨6, x 0, x 1, x 2⟩).1 ∧
    eval x (check (ringOps MP) symPar).2.1 = (check (ringOps ℤ) ⟨6, x 0, x 1, x 2⟩).2.1 ∧
    eval x (check (ringOps MP) symPar).2.2 = (check (ringOps ℤ) ⟨6, x 0, x 1, x 2⟩).2.2 :=
  check_rel (resp_hom (eval x)) (rp_eval x)

theorem sym_check0 : (check (ringOps MP) symPar).1 = 0 := by
  refine eq_zero_of_grid _ ![15, 7, 10] (fun i => ?_) (fun x hx => ?_)
  · have h := fun i => (check_rel (resp_deg i) (rp_deg i)).1
    fin_cases i
    · simpa [check_bd0.1] using h 0
    · simpa [check_bd0.2.1] using h 1
    · simpa [check_bd0.2.2] using h 2
  · rw [(eval_check _).1]
    exact grid0 _ (hx 0) _ (hx 1) _ (hx 2)

theorem sym_checkE : (check (ringOps MP) symPar).2.1 = 0 := by
  refine eq_zero_of_grid _ ![17, 0, 14] (fun i => ?_) (fun x hx => ?_)
  · have h := fun i => (check_rel (resp_deg i) (rp_deg i)).2.1
    fin_cases i
    · simpa [check_bdF.1] using h 0
    · simpa [check_bdF.2.1] using h 1
    · simpa [check_bdF.2.2.1] using h 2
  · rw [(eval_check _).2.1]
    have h1 : x 1 = 0 := by simpa using hx 1
    simp only [h1, Nat.cast_zero]
    exact gridE _ (hx 0) _ (hx 2)

theorem sym_checkO : (check (ringOps MP) symPar).2.2 = 0 := by
  refine eq_zero_of_grid _ ![17, 0, 14] (fun i => ?_) (fun x hx => ?_)
  · have h := fun i => (check_rel (resp_deg i) (rp_deg i)).2.2
    fin_cases i
    · simpa [check_bdF.2.2.2.1] using h 0
    · simpa [check_bdF.2.2.2.2.1] using h 1
    · simpa [check_bdF.2.2.2.2.2] using h 2
  · rw [(eval_check _).2.2]
    have h1 : x 1 = 0 := by simpa using hx 1
    simp only [h1, Nat.cast_zero]
    exact gridO _ (hx 0) _ (hx 2)

/-- **The three identities** at every integer point. -/
theorem check_eq_zero (L j k : ℤ) : (check (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0 ∧
    (check (ringOps ℤ) ⟨6, L, j, k⟩).2.1 = 0 ∧ (check (ringOps ℤ) ⟨6, L, j, k⟩).2.2 = 0 := by
  have h := eval_check ![L, j, k]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  rw [← h.1, ← h.2.1, ← h.2.2, sym_check0, sym_checkE, sym_checkO]
  simp

/-- **The pole test** (the core of note §13–15): for `L, j, k ≥ 1`, if both pole coefficients of
the linearized rank numerator vanish, then `(j, k) = (1, 1)`, the translation modes. -/
theorem pole_eq_zero {L j k : ℤ} (hL : 1 ≤ L) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h0 : (pole (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0) (h1 : (pole (ringOps ℤ) ⟨6, L, j, k⟩).2 = 0) :
    j = 1 ∧ k = 1 :=
  pole_zero_imp check_eq_zero hL hj hk h0 h1

end PlasmaLean.Fields.PoleJet
