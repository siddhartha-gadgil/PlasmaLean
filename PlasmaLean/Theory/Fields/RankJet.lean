/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSRankIdentity
public import PlasmaLean.Theory.Fields.CylAlgebra
public import PlasmaLean.Theory.Fields.QSLinearSystem

/-!
# The rank form `R(B)` from the jets of `B`

`R(B) = ∇q · (∇p × ∇w)` (`QSRank.rankForm`) is a polynomial in the components of `B` and their
partial derivatives up to order three. This file makes that statement computable:

* `Ex`: polynomial expressions in jet variables `var i α` (`∂_α B_i`, with `α` an ordered list
  of directions, `var i (j :: α) = ∂_j ∂_α B_i`) and rational constants; `Ex.der j` is the formal
  partial derivative (product rule), `Ex.eval G` the value for a jet family `G`, and `Ex.evalQ t`
  the value for a table `t` of rational jet values;
* `IsJet G U`: on `U`, each `G i α` has partial derivatives `G i (j :: α)`;
  `Ex.hasFDerivAt`: then `Ex.eval G e` has partial derivatives `Ex.eval G (Ex.der j e)`;
* `qE`, `pE = alongE qE`, `wE = alongE pE`: expressions for `q = |B|²`, `p = B · ∇q`,
  `w = B · ∇p`;
* **`rankForm_eq_jet`**: if `B = (G 0 [], G 1 [], G 2 [])` on an open set `U` carrying the jet
  family `G`, then on `U` `R(B)` is the triple product of the formal gradients of `qE`, `pE`,
  `wE` (`gradE`); **`rankForm_eq_evalQ`**: at a point where the jets of order `≤ 3` take the
  rational values `t i α`, `R(B)` is the rational number `rankQ t`.

Used for the QA2R field (`Design/DommaschkQA2RRank`), where the `120` values
`∂_α B_i(x_*)`, `|α| ≤ 3`, are exact rationals.
-/

open scoped RealInnerProductSpace Topology
open InnerProductSpace WithLp Filter

public section
noncomputable section

namespace PlasmaLean.Fields.RankJet
open PlasmaLean.Fields PlasmaLean.Fields.QSRank PlasmaLean.Fields.CylAlgebra
open PlasmaLean.Fields.QSLinear (inner_coords cross_apply_zero cross_apply_one cross_apply_two)

/-- Polynomial expressions in the jet variables `∂_α B_i`. -/
inductive Ex where
  /-- The jet variable `∂_α B_i` (`α` ordered, outermost derivative first). -/
  | var (i : Fin 3) (α : List (Fin 3))
  /-- A rational constant. -/
  | const (c : ℚ)
  /-- Sum. -/
  | add (a b : Ex)
  /-- Product. -/
  | mul (a b : Ex)

namespace Ex

/-- Formal partial derivative `∂_j` (product rule). -/
@[expose] def der (j : Fin 3) : Ex → Ex
  | var i α => var i (j :: α)
  | const _ => const 0
  | add a b => add (a.der j) (b.der j)
  | mul a b => add (mul (a.der j) b) (mul a (b.der j))

/-- Value for a jet family `G`. -/
@[expose] def eval (G : Fin 3 → List (Fin 3) → Space → ℝ) : Ex → Space → ℝ
  | var i α => G i α
  | const c => fun _ => (c : ℝ)
  | add a b => fun y => a.eval G y + b.eval G y
  | mul a b => fun y => a.eval G y * b.eval G y

/-- Value for a table of rational jet values (computable). -/
@[expose] def evalQ (t : Fin 3 → List (Fin 3) → ℚ) : Ex → ℚ
  | var i α => t i α
  | const c => c
  | add a b => a.evalQ t + b.evalQ t
  | mul a b => a.evalQ t * b.evalQ t

/-- The largest jet order occurring. -/
@[expose] def maxLen : Ex → ℕ
  | var _ α => α.length
  | const _ => 0
  | add a b => max a.maxLen b.maxLen
  | mul a b => max a.maxLen b.maxLen

theorem maxLen_der (j : Fin 3) (e : Ex) : (e.der j).maxLen ≤ e.maxLen + 1 := by
  induction e with
  | var i α => simp [der, maxLen]
  | const c => simp [der, maxLen]
  | add a b iha ihb => simp only [der, maxLen]; omega
  | mul a b iha ihb => simp only [der, maxLen]; omega

/-- Evaluation at a point where the jets of order `≤ n` take the tabulated values. -/
theorem eval_eq_evalQ {G : Fin 3 → List (Fin 3) → Space → ℝ} {t : Fin 3 → List (Fin 3) → ℚ}
    {x : Space} {n : ℕ} (h : ∀ i α, α.length ≤ n → G i α x = t i α) (e : Ex)
    (he : e.maxLen ≤ n) : e.eval G x = (e.evalQ t : ℝ) := by
  induction e with
  | var i α => exact h i α he
  | const c => rfl
  | add a b iha ihb =>
    simp only [maxLen, max_le_iff] at he
    simp only [eval, evalQ, iha he.1, ihb he.2, Rat.cast_add]
  | mul a b iha ihb =>
    simp only [maxLen, max_le_iff] at he
    simp only [eval, evalQ, iha he.1, ihb he.2, Rat.cast_mul]

end Ex

/-- **A jet family on `U`**: each `G i α` has, at every point of `U`, the partial derivatives
`G i (j :: α)`. -/
@[expose] def IsJet (G : Fin 3 → List (Fin 3) → Space → ℝ) (U : Set Space) : Prop :=
  ∀ i α, ∀ y ∈ U,
    HasFDerivAt (G i α) (lin (G i (0 :: α) y) (G i (1 :: α) y) (G i (2 :: α) y)) y

/-- **Soundness of the formal derivative.** -/
theorem Ex.hasFDerivAt {G : Fin 3 → List (Fin 3) → Space → ℝ} {U : Set Space} (hG : IsJet G U)
    (e : Ex) {y : Space} (hy : y ∈ U) :
    HasFDerivAt (e.eval G)
      (lin ((e.der 0).eval G y) ((e.der 1).eval G y) ((e.der 2).eval G y)) y := by
  induction e with
  | var i α => exact hG i α y hy
  | const c =>
    refine (hasFDerivAt_const (c : ℝ) y).congr_fderiv ?_
    ext v; simp [Ex.der, Ex.eval, lin_apply]
  | add a b iha ihb =>
    refine (iha.add ihb).congr_fderiv ?_
    rw [lin_add]; rfl
  | mul a b iha ihb =>
    refine (iha.mul ihb).congr_fderiv ?_
    ext v
    simp only [Ex.der, Ex.eval, lin_apply, add_apply,
      smul_apply, smul_eq_mul]
    ring

/-- The formal gradient of an expression. -/
@[expose] def gradE (G : Fin 3 → List (Fin 3) → Space → ℝ) (e : Ex) (y : Space) : Space :=
  toLp 2 ![(e.der 0).eval G y, (e.der 1).eval G y, (e.der 2).eval G y]

/-- `B · ∇e` as an expression. -/
@[expose] def alongE (e : Ex) : Ex :=
  .add (.add (.mul (.var 0 []) (e.der 0)) (.mul (.var 1 []) (e.der 1)))
    (.mul (.var 2 []) (e.der 2))

/-- `q = |B|²`. -/
@[expose] def qE : Ex :=
  .add (.add (.mul (.var 0 []) (.var 0 [])) (.mul (.var 1 []) (.var 1 [])))
    (.mul (.var 2 []) (.var 2 []))

/-- `p = B · ∇q`. -/
@[expose] def pE : Ex := alongE qE

/-- `w = B · ∇p`. -/
@[expose] def wE : Ex := alongE pE

theorem maxLen_alongE (e : Ex) : (alongE e).maxLen ≤ e.maxLen + 1 := by
  have h0 := Ex.maxLen_der 0 e
  have h1 := Ex.maxLen_der 1 e
  have h2 := Ex.maxLen_der 2 e
  simp only [alongE, Ex.maxLen, List.length_nil]
  omega

theorem maxLen_qE : qE.maxLen = 0 := rfl

theorem maxLen_pE : pE.maxLen ≤ 1 := by
  have := maxLen_alongE qE; rw [maxLen_qE] at this; exact this

theorem maxLen_wE : wE.maxLen ≤ 2 := by
  have := maxLen_alongE pE; have := maxLen_pE; rw [wE]; omega

/-- The gradient from a derivative in coordinates. -/
theorem gradient_eq_of_lin {f : Space → ℝ} {a b c : ℝ} {x : Space}
    (h : HasFDerivAt f (lin a b c) x) : gradient f x = toLp 2 ![a, b, c] := by
  have hc : ∀ i : Fin 3, gradient f x i = lin a b c (EuclideanSpace.single i 1) := fun i => by
    rw [← h.fderiv, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  ext i
  fin_cases i <;> simp [hc, lin_apply]

/-- If `f = e.eval G` on the open set `U`, then `B · ∇f = (alongE e).eval G` on `U`. -/
theorem along_eq_alongE {G : Fin 3 → List (Fin 3) → Space → ℝ} {U : Set Space} (hU : IsOpen U)
    (hG : IsJet G U) {B : Space → Space}
    (hB : ∀ y ∈ U, B y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y]) {f : Space → ℝ} {e : Ex}
    (hf : ∀ y ∈ U, f y = e.eval G y) {y : Space} (hy : y ∈ U) :
    along B f y = (alongE e).eval G y := by
  have hev : f =ᶠ[𝓝 y] e.eval G := Filter.eventually_of_mem (hU.mem_nhds hy) hf
  rw [along, hev.fderiv_eq, (e.hasFDerivAt hG hy).fderiv, lin_apply, hB y hy]
  simp [alongE, Ex.eval]
  ring

/-- **`R(B)` from the jets of `B`.** -/
theorem rankForm_eq_jet {G : Fin 3 → List (Fin 3) → Space → ℝ} {U : Set Space} (hU : IsOpen U)
    (hG : IsJet G U) {B : Space → Space}
    (hB : ∀ y ∈ U, B y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y]) {x : Space} (hx : x ∈ U) :
    rankForm B x = tripleDet (gradE G qE x) (gradE G pE x) (gradE G wE x) := by
  have hq : ∀ y ∈ U, qB B y = qE.eval G y := fun y hy => by
    rw [qB, hB y hy, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, qE, Ex.eval, sq]
  have hp : ∀ y ∈ U, pB B y = pE.eval G y := fun y hy =>
    along_eq_alongE hU hG hB hq hy
  have hw : ∀ y ∈ U, wB B y = wE.eval G y := fun y hy =>
    along_eq_alongE hU hG hB hp hy
  have hgrad : ∀ {f : Space → ℝ} {e : Ex}, (∀ y ∈ U, f y = e.eval G y) →
      gradient f x = gradE G e x := fun {f e} hf => by
    have hev : f =ᶠ[𝓝 x] e.eval G := Filter.eventually_of_mem (hU.mem_nhds hx) hf
    rw [gradE, ← gradient_eq_of_lin ((e.hasFDerivAt hG hx).congr_of_eventuallyEq hev)]
  rw [rankForm, hgrad hq, hgrad hp, hgrad hw]

/-- The rational triple product. -/
@[expose] def tripleQ (a b c : Fin 3 → ℚ) : ℚ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The rational gradient row of an expression. -/
@[expose] def rowQ (t : Fin 3 → List (Fin 3) → ℚ) (e : Ex) : Fin 3 → ℚ :=
  fun j => (e.der j).evalQ t

/-- The rank form as a rational number, from a table of jet values. -/
@[expose] def rankQ (t : Fin 3 → List (Fin 3) → ℚ) : ℚ :=
  tripleQ (rowQ t qE) (rowQ t pE) (rowQ t wE)

/-- The formal gradient at a tabulated point. -/
theorem gradE_eq {G : Fin 3 → List (Fin 3) → Space → ℝ} {t : Fin 3 → List (Fin 3) → ℚ}
    {x : Space} (h : ∀ i α, α.length ≤ 3 → G i α x = t i α) {e : Ex} (he : e.maxLen ≤ 2) :
    gradE G e x = toLp 2 ![(rowQ t e 0 : ℝ), rowQ t e 1, rowQ t e 2] := by
  have hd : ∀ j, (e.der j).eval G x = (rowQ t e j : ℝ) := fun j =>
    Ex.eval_eq_evalQ h _ ((Ex.maxLen_der j e).trans (by omega))
  rw [gradE, hd, hd, hd]

/-- **`R(B)` at a point with rational jets** is the rational number `rankQ t`. -/
theorem rankForm_eq_rankQ {G : Fin 3 → List (Fin 3) → Space → ℝ} {U : Set Space}
    (hU : IsOpen U) (hG : IsJet G U) {B : Space → Space}
    (hB : ∀ y ∈ U, B y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y]) {x : Space} (hx : x ∈ U)
    {t : Fin 3 → List (Fin 3) → ℚ} (h : ∀ i α, α.length ≤ 3 → G i α x = t i α) :
    rankForm B x = (rankQ t : ℝ) := by
  rw [rankForm_eq_jet hU hG hB hx, gradE_eq h (by rw [maxLen_qE]; omega),
    gradE_eq h (maxLen_pE.trans (by omega)), gradE_eq h maxLen_wE, tripleDet, rankQ, tripleQ]
  simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]
  push_cast
  simp

/-- **The gradients of `q`, `p`, `w` at a point with rational jets** are the rows `rowQ t`. -/
theorem gradient_eq_rowQ {G : Fin 3 → List (Fin 3) → Space → ℝ} {U : Set Space}
    (hU : IsOpen U) (hG : IsJet G U) {B : Space → Space}
    (hB : ∀ y ∈ U, B y = toLp 2 ![G 0 [] y, G 1 [] y, G 2 [] y]) {x : Space} (hx : x ∈ U)
    {t : Fin 3 → List (Fin 3) → ℚ} (h : ∀ i α, α.length ≤ 3 → G i α x = t i α) :
    gradient (qB B) x = toLp 2 ![(rowQ t qE 0 : ℝ), rowQ t qE 1, rowQ t qE 2] ∧
    gradient (pB B) x = toLp 2 ![(rowQ t pE 0 : ℝ), rowQ t pE 1, rowQ t pE 2] ∧
    gradient (wB B) x = toLp 2 ![(rowQ t wE 0 : ℝ), rowQ t wE 1, rowQ t wE 2] := by
  have hq : ∀ y ∈ U, qB B y = qE.eval G y := fun y hy => by
    rw [qB, hB y hy, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, qE, Ex.eval, sq]
  have hp : ∀ y ∈ U, pB B y = pE.eval G y := fun y hy =>
    along_eq_alongE hU hG hB hq hy
  have hw : ∀ y ∈ U, wB B y = wE.eval G y := fun y hy =>
    along_eq_alongE hU hG hB hp hy
  have hgrad : ∀ {f : Space → ℝ} {e : Ex}, (∀ y ∈ U, f y = e.eval G y) →
      gradient f x = gradE G e x := fun {f e} hf => by
    have hev : f =ᶠ[𝓝 x] e.eval G := Filter.eventually_of_mem (hU.mem_nhds hx) hf
    rw [gradE, ← gradient_eq_of_lin ((e.hasFDerivAt hG hx).congr_of_eventuallyEq hev)]
  rw [hgrad hq, hgrad hp, hgrad hw, gradE_eq h (by rw [maxLen_qE]; omega),
    gradE_eq h (maxLen_pE.trans (by omega)), gradE_eq h maxLen_wE]
  exact ⟨rfl, rfl, rfl⟩

end PlasmaLean.Fields.RankJet
