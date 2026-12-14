/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2R
public import PlasmaLean.Theory.Fields.RankJet

/-!
# The jets of the QA2R field (`field candidate`)

The components of the QA2R field `B = field candidate` (`DommaschkQA2R`) are, off the `z`-axis,
rational combinations of cylindrical potentials:
`B_i = eval (tor i) + Σ_k (a_k scale_k) eval (d i (P k))`, with `tor` the toroidal field
`∇φ = (−y, x, 0)/r₂`. This file

* defines the jet family `G i α = Σ c · eval (applyD α f)` (`applyD`: iterated formal derivatives,
  zero monomials dropped) and proves `isJet : IsJet G domain` and `field_eq` (`B = (G i [])ᵢ`);
* evaluates at `x_* = (1, 0, 1/32)` exactly: there `r₂ = 1` and `log r₂ = 0`, so every monomial
  has the rational value `c (1/32)^j` or `0` (`evalPt`, `eval_xstar`), and
  `G i α x_* = jvQ i α ∈ ℚ` (`G_xstar`);
* lists the multi-indices of length `≤ n` (`allMI`, `mem_allMI`).

The `120` values `jvQ i α`, `|α| ≤ 3`, are tabulated in `DommaschkQA2RRankData` and checked by
kernel evaluation in `DommaschkQA2RRankCheck00`–`22`.
-/

public section
noncomputable section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields PlasmaLean.Fields.CylAlgebra PlasmaLean.Fields.RankJet PlasmaLean.Vacuum
open WithLp

/-- Formal partial derivative with the zero monomials dropped. -/
@[expose] def dF (j : Fin 3) (f : CylPoly) : CylPoly := (d j f).filter fun m => m.c != 0

/-- Iterated formal derivative: `applyD (j :: α) f = ∂_j (applyD α f)`. -/
@[expose] def applyD : List (Fin 3) → CylPoly → CylPoly
  | [], f => f
  | j :: α, f => dF j (applyD α f)

/-- The toroidal field `∇φ = (−y, x, 0)/r₂` as cylindrical potentials. -/
@[expose] def tor : Fin 3 → CylPoly :=
  ![[⟨-1, 0, 1, 0, -1, 0⟩], [⟨1, 1, 0, 0, -1, 0⟩], []]

/-- The `i`-th component of the QA2R field as a rational combination of potentials. -/
@[expose] def comp (i : Fin 3) : List (ℚ × CylPoly) :=
  (1, tor i) :: (List.finRange 42).map fun k => (candidate k * scale k, d i (P k))

/-- The value of a rational combination of the `α`-derivatives. -/
@[expose] def combEval (L : List (ℚ × CylPoly)) (α : List (Fin 3)) (y : Space) : ℝ :=
  (L.map fun cf => (cf.1 : ℝ) * eval (applyD α cf.2) y).sum

/-- **The jet family of the QA2R field**: `G i α = ∂_α B_i` off the axis. -/
@[expose] def G (i : Fin 3) (α : List (Fin 3)) (y : Space) : ℝ := combEval (comp i) α y

theorem eval_dF (j : Fin 3) (f : CylPoly) (y : Space) : eval (dF j f) y = eval (d j f) y :=
  eval_filter_ne_zero _ _

theorem hasFDerivAt_combEval (L : List (ℚ × CylPoly)) (α : List (Fin 3)) {y : Space}
    (hy : r2 y ≠ 0) :
    HasFDerivAt (combEval L α)
      (lin (combEval L (0 :: α) y) (combEval L (1 :: α) y) (combEval L (2 :: α) y)) y := by
  induction L with
  | nil =>
    refine (hasFDerivAt_const (0 : ℝ) y).congr_fderiv ?_
    ext v; simp [combEval, lin_apply]
  | cons cf L ih =>
    have h1 := (hasFDerivAt_eval (applyD α cf.2) hy).const_mul (cf.1 : ℝ)
    have h2 := h1.add ih
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp [combEval])
    ext v
    simp only [combEval, List.map_cons, List.sum_cons, applyD, eval_dF, lin_apply,
      add_apply, smul_apply, smul_eq_mul]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

/-- **`G` is a jet family off the axis.** -/
theorem isJet : IsJet G CylAlgebra.domain := fun i α _ hy =>
  hasFDerivAt_combEval (comp i) α (ne_of_gt hy)

theorem combEval_cons (cf : ℚ × CylPoly) (L : List (ℚ × CylPoly)) (α : List (Fin 3))
    (y : Space) : combEval (cf :: L) α y = cf.1 * eval (applyD α cf.2) y + combEval L α y := by
  simp [combEval]

theorem combEval_finRange (g : Fin 42 → CylPoly) (y : Space) :
    combEval ((List.finRange 42).map fun k => (candidate k * scale k, g k)) [] y =
      ∑ k, ((candidate k : ℝ) * scale k) * eval (g k) y := by
  rw [Fin.sum_univ_def]
  simp [combEval, applyD, Function.comp_def]

/-- **The QA2R field in components.** -/
theorem field_eq (y : Space) :
    field candidate y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y] := by
  ext i
  fin_cases i <;>
  simp [field, G, comp, combEval_cons, combEval_finRange, applyD, tor,
    RationalStellarator.toroidal, RationalStellarator.winv, RationalStellarator.r2,
    CylAlgebra.r2, Mono.eval, gradField, d]

/-! ## Exact values at `x_* = (1, 0, 1/32)` -/

/-- The point `x_* = (1, 0, 1/32)`. -/
@[expose] def xstar : Space := toLp 2 ![1, 0, 1 / 32]

theorem r2_xstar : r2 xstar = 1 := by simp [r2, xstar]

theorem xstar_mem : xstar ∈ CylAlgebra.domain := by
  change 0 < r2 xstar; rw [r2_xstar]; norm_num

/-- The value of a cylindrical potential at `x_*` (computable). -/
@[expose] def evalPt (f : CylPoly) : ℚ :=
  (f.map fun m => if m.b == 0 && m.q == 0 then (m.c : ℚ) * (1 / 32) ^ m.j else 0).sum

theorem eval_xstar (f : CylPoly) : eval f xstar = (evalPt f : ℝ) := by
  induction f with
  | nil => simp [evalPt]
  | cons m f ih =>
    rw [eval_cons, ih]
    simp only [evalPt, List.map_cons, List.sum_cons, Rat.cast_add]
    congr 1
    simp only [Mono.eval, r2_xstar, Real.log_one, one_zpow, mul_one]
    simp only [xstar]
    rcases Nat.eq_zero_or_pos m.b with hb | hb <;> rcases Nat.eq_zero_or_pos m.q with hq | hq
    · simp [hb, hq]
    · simp [hb, hq.ne', zero_pow hq.ne']
    · simp [hb.ne', zero_pow hb.ne']
    · simp [hb.ne', zero_pow hb.ne']

/-- The jet values at `x_*` (computable). -/
@[expose] def jvQ (i : Fin 3) (α : List (Fin 3)) : ℚ :=
  ((comp i).map fun cf => if cf.1 == 0 then 0 else cf.1 * evalPt (applyD α cf.2)).sum

theorem G_xstar (i : Fin 3) (α : List (Fin 3)) : G i α xstar = (jvQ i α : ℝ) := by
  rw [G, jvQ]
  induction comp i with
  | nil => simp [combEval]
  | cons cf L ih =>
    simp only [combEval, List.map_cons, List.sum_cons, Rat.cast_add] at ih ⊢
    rw [ih, eval_xstar]
    congr 1
    by_cases hc : cf.1 = 0
    · simp [hc]
    · simp [hc]

/-! ## Multi-indices -/

/-- All multi-indices of length `≤ n`. -/
@[expose] def allMI : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => [] :: (List.finRange 3).flatMap fun j => (allMI n).map (j :: ·)

theorem mem_allMI : ∀ (n : ℕ) (α : List (Fin 3)), α.length ≤ n → α ∈ allMI n
  | 0, [], _ => by simp [allMI]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [allMI]
  | n + 1, j :: α, h => by
    simp only [allMI, List.mem_cons, List.mem_flatMap, List.mem_finRange, List.mem_map,
      true_and]
    exact Or.inr ⟨j, α, mem_allMI n α (by simpa using h), rfl⟩

/-- The multi-indices of length `≤ 3` in three chunks: chunk `c` holds the multi-indices
`c :: β`, `|β| = 2`, and chunk `0` also those of length `≤ 2`. -/
@[expose] def chunk (c : Fin 3) : List (List (Fin 3)) :=
  (if c = 0 then allMI 2 else []) ++ ((allMI 2).filter fun β => β.length == 2).map (c :: ·)

theorem mem_chunk (α : List (Fin 3)) (hα : α.length ≤ 3) : ∃ c, α ∈ chunk c := by
  rcases Nat.lt_or_ge α.length 3 with h | h
  · exact ⟨0, by simp [chunk, mem_allMI 2 α (by omega)]⟩
  · match α, hα, h with
    | c :: β, hα, h =>
      refine ⟨c, ?_⟩
      have hβ : β.length = 2 := by simp at hα h; omega
      simp only [chunk, List.mem_append, List.mem_map, List.mem_filter, List.cons.injEq]
      exact Or.inr ⟨β, ⟨mem_allMI 2 β (by omega), by simp [hβ]⟩, trivial, rfl⟩

/-- From kernel-checked chunks: the jets of order `≤ 3` at `x_*` are the tabulated values. -/
theorem G_xstar_eq_of_check {t : Fin 3 → List (Fin 3) → ℚ}
    (h : ∀ i c : Fin 3, ((chunk c).all fun α => jvQ i α == t i α) = true) (i : Fin 3)
    (α : List (Fin 3)) (hα : α.length ≤ 3) : G i α xstar = (t i α : ℝ) := by
  rw [G_xstar]
  obtain ⟨c, hc⟩ := mem_chunk α hα
  have := List.all_eq_true.mp (h i c) α hc
  rw [beq_iff_eq.mp this]

end PlasmaLean.Design.DommaschkQA2R
