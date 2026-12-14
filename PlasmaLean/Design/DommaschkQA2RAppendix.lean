/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.DommaschkQA2RPaper
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# The QA2R records are the printed Appendix A definition (paper, Appendix A, Table 1)

The paper defines `V_k = trig_k(m_k φ) F_k(R, z)` with `F_k = D_{m,l}` or `N_{m,l}`
(`m = m_k`, `l = l_k ≤ 5`) by the Cauchy problem
`F_RR + F_R/R − m² F/R² + F_zz = 0` (`R > 0`), `(F, F_R)|_{R=1} = (z^l/l!, 0)` for `D_{m,l}`
and `(0, z^l/l!)` for `N_{m,l}`, with the printed record layout and the coefficients of Table 1.
Here, for the records `paperRec` of `DommaschkQA2RPaperData` (used by `field_eq_paper`):

1. **`layout_eq`**: the trigonometric factor and `m` of every record agree with the printed
   layout `layout k = (cos?, m, D?, l)`;
2. **`radial_pde`**, **`cauchy_value`**, **`cauchy_deriv`**: every record's monomial sum
   `F_k = Σ c R^p (log R)^i z^j` satisfies the radial equation for `R > 0` and has the Cauchy
   data at `R = 1` of its type and `l` from the layout (kernel checks of a symbolic operator,
   `opList`, with soundness theorems `radialSum_dR`, `radialSum_dz`, `radialSum_normalize`);
3. **`recurrence_unique`**: the paper's construction `f_j'' − m² f_j = −e^{2u} f_{j+2}`,
   `f_j = 0` for `j > l`, determines the `f_j` from their data at `u = 0` (ODE uniqueness,
   solved downward);
4. **`table1`**, **`paperA_eq_table1`**, **`table1_labels`**: the 33 rows of Table 1 as
   printed (`k`, label, `a_k`); `paperA k` is the table entry for `k` and zero otherwise, and
   each row's label is `layout k`.

The examples of the paper: `F_0 = D_{0,1} = z` (`F0_eq`), `F_7 = N_{2,0} = (R² − R⁻²)/4`
(`F7_eq`).
-/

open Real Filter Topology

public section
noncomputable section
namespace PlasmaLean.Design.DommaschkQA2R
open PlasmaLean.Fields.CylAlgebra

/-! ## The printed layout -/

/-- A label `trig(m φ) D_{m,l}` or `trig(m φ) N_{m,l}` (`trig = 1` written as `cos`, `m = 0`). -/
structure AppLabel where
  /-- `cos` (`true`) or `sin` (`false`). -/
  cosine : Bool
  /-- Azimuthal mode number. -/
  m : ℕ
  /-- `D` (`true`) or `N` (`false`). -/
  isD : Bool
  /-- The power `l` of the Cauchy data. -/
  l : ℕ

/-- Equality test for labels. -/
@[expose] def AppLabel.eqb (a b : AppLabel) : Bool :=
  a.cosine == b.cosine && a.m == b.m && a.isD == b.isD && a.l == b.l

theorem AppLabel.eq_of_eqb {a b : AppLabel} (h : a.eqb b = true) : a = b := by
  obtain ⟨c, m, d, l⟩ := a
  obtain ⟨c', m', d', l'⟩ := b
  simp only [AppLabel.eqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- **The printed layout**: `k = 0, …, 5` are `D, N` for `m = 0`, `l = 1, 3, 5`; then three
blocks of twelve for `m = 2, 4, 6`, each `D, N` for `l = 0, …, 5`, with `sin` for even `l` and
`cos` for odd `l`. -/
@[expose] def layoutN (k : ℕ) : AppLabel :=
  if k < 6 then ⟨true, 0, k % 2 == 0, 2 * (k / 2) + 1⟩
  else ⟨(k - 6) % 12 / 2 % 2 == 1, 2 * ((k - 6) / 12 + 1), (k - 6) % 12 % 2 == 0,
    (k - 6) % 12 / 2⟩

/-- The layout of record `k`. -/
@[expose] def layout (k : Fin 42) : AppLabel := layoutN k.val

/-- **1. The records follow the printed layout** (trigonometric factor and `m`). -/
theorem layout_eq : ∀ k : Fin 42,
    (paperRec k).cosine = (layout k).cosine ∧ (paperRec k).m = (layout k).m := by
  kernel_fact

/-! ## The radial operator on monomial sums -/

/-- The value of one term `c R^p (log R)^i z^j`. -/
@[expose] def termVal (t : PTerm) (R z : ℝ) : ℝ :=
  (t.c : ℝ) * R ^ t.p * Real.log R ^ t.i * z ^ t.j

theorem radialSum_nil (R z : ℝ) : radialSum [] R z = 0 := rfl

theorem radialSum_cons (t : PTerm) (ts : List PTerm) (R z : ℝ) :
    radialSum (t :: ts) R z = termVal t R z + radialSum ts R z := by
  simp [radialSum, termVal]

theorem radialSum_append (s t : List PTerm) (R z : ℝ) :
    radialSum (s ++ t) R z = radialSum s R z + radialSum t R z := by
  simp [radialSum]

theorem radialSum_flatMap (ts : List PTerm) (g : PTerm → List PTerm) (R z : ℝ) :
    radialSum (ts.flatMap g) R z = (ts.map fun t => radialSum (g t) R z).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [List.flatMap_cons, radialSum_append, ih]

/-- `∂_R` of a term: `c p R^{p−1} ℓ^i z^j + c i R^{p−1} ℓ^{i−1} z^j`. -/
@[expose] def dRterm (t : PTerm) : List PTerm :=
  [⟨t.c * t.p, t.p - 1, t.i, t.j⟩, ⟨t.c * t.i, t.p - 1, t.i - 1, t.j⟩]

/-- `∂_R` of a monomial sum. -/
@[expose] def dR (ts : List PTerm) : List PTerm := ts.flatMap dRterm

/-- `∂_z` of a monomial sum. -/
@[expose] def dz (ts : List PTerm) : List PTerm :=
  ts.flatMap fun t => [⟨t.c * t.j, t.p, t.i, t.j - 1⟩]

/-- `a R^s · F`. -/
@[expose] def shiftR (s : ℤ) (a : ℚ) (ts : List PTerm) : List PTerm :=
  ts.map fun t => ⟨a * t.c, t.p + s, t.i, t.j⟩

/-- **The radial operator** `F_RR + R⁻¹ F_R − m² R⁻² F + F_zz` on monomial sums. -/
@[expose] def opList (m : ℕ) (ts : List PTerm) : List PTerm :=
  dR (dR ts) ++ shiftR (-1) 1 (dR ts) ++ shiftR (-2) (-((m : ℚ) ^ 2)) ts ++ dz (dz ts)

theorem hasDerivAt_termVal (t : PTerm) {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (fun R => termVal t R z) (radialSum (dRterm t) R z) R := by
  have h1 := hasDerivAt_zpow t.p R (Or.inl hR.ne')
  have h2 : HasDerivAt (fun x => Real.log x ^ t.i) (t.i * Real.log R ^ (t.i - 1) * R⁻¹) R :=
    (Real.hasDerivAt_log hR.ne').pow t.i
  have h := ((h1.mul h2).const_mul (t.c : ℝ)).mul_const (z ^ t.j)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [radialSum, dRterm, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [zpow_sub_one₀ hR.ne']
    push_cast
    ring
  · simp only [termVal, Pi.mul_apply]
    ring

theorem radialSum_dR (ts : List PTerm) {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivAt (fun R => radialSum ts R z) (radialSum (dR ts) R z) R := by
  induction ts with
  | nil => simpa [radialSum_nil, dR] using hasDerivAt_const R (0 : ℝ)
  | cons t ts ih =>
    simp only [radialSum_cons, dR, List.flatMap_cons, radialSum_append]
    exact (hasDerivAt_termVal t hR z).add ih

theorem radialSum_dz (ts : List PTerm) (R z : ℝ) :
    HasDerivAt (fun z => radialSum ts R z) (radialSum (dz ts) R z) z := by
  induction ts with
  | nil => simpa [radialSum_nil, dz] using hasDerivAt_const z (0 : ℝ)
  | cons t ts ih =>
    simp only [radialSum_cons, dz, List.flatMap_cons, radialSum_append]
    refine HasDerivAt.add ?_ ih
    have h := (hasDerivAt_pow t.j z).const_mul ((t.c : ℝ) * R ^ t.p * Real.log R ^ t.i)
    refine h.congr_deriv ?_
    simp only [radialSum_nil, termVal]
    push_cast
    ring

theorem radialSum_shiftR (s : ℤ) (a : ℚ) (ts : List PTerm) {R : ℝ} (hR : R ≠ 0) (z : ℝ) :
    radialSum (shiftR s a ts) R z = a * R ^ s * radialSum ts R z := by
  induction ts with
  | nil => simp [shiftR, radialSum_nil]
  | cons t ts ih =>
    simp only [shiftR, List.map_cons] at ih ⊢
    rw [radialSum_cons, radialSum_cons, ih, termVal, termVal, zpow_add₀ hR]
    push_cast
    ring

/-! ## Collecting terms -/

/-- Add a term to a list, merging it with a term of the same monomial. -/
@[expose] def addTerm (t : PTerm) : List PTerm → List PTerm
  | [] => [t]
  | s :: l => if s.p == t.p && s.i == t.i && s.j == t.j then ⟨s.c + t.c, s.p, s.i, s.j⟩ :: l
      else s :: addTerm t l

/-- Collect like terms. -/
@[expose] def normalize (ts : List PTerm) : List PTerm := ts.foldr addTerm []

/-- Every collected coefficient is zero. -/
@[expose] def isZeroList (ts : List PTerm) : Bool := (normalize ts).all fun t => t.c == 0

theorem radialSum_addTerm (t : PTerm) (l : List PTerm) (R z : ℝ) :
    radialSum (addTerm t l) R z = termVal t R z + radialSum l R z := by
  induction l with
  | nil => simp [addTerm, radialSum_cons, radialSum_nil]
  | cons s l ih =>
    simp only [addTerm]
    split_ifs with h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hp, hi⟩, hj⟩ := h
      rw [radialSum_cons, radialSum_cons, termVal, termVal, termVal, hp, hi, hj]
      push_cast
      ring
    · rw [radialSum_cons, radialSum_cons, ih]
      ring

theorem radialSum_normalize (ts : List PTerm) (R z : ℝ) :
    radialSum (normalize ts) R z = radialSum ts R z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [normalize, List.foldr_cons] at ih ⊢
    rw [radialSum_addTerm, ih, radialSum_cons]

theorem radialSum_eq_zero_of_isZeroList {ts : List PTerm} (h : isZeroList ts = true)
    (R z : ℝ) : radialSum ts R z = 0 := by
  rw [← radialSum_normalize]
  simp only [isZeroList, List.all_eq_true, beq_iff_eq] at h
  generalize normalize ts = l at h
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [radialSum_cons, ih fun s hs => h s (List.mem_cons_of_mem _ hs), termVal,
      h t List.mem_cons_self]
    simp

/-- **Soundness of the operator check**: if `opList m ts` collects to zero, the monomial sum
satisfies `F_RR + F_R/R − m² F/R² + F_zz = 0` for `R > 0`. -/
theorem radial_pde_of_check {m : ℕ} {ts : List PTerm} (h : isZeroList (opList m ts) = true)
    {R : ℝ} (hR : 0 < R) (z : ℝ) :
    deriv (fun R => deriv (fun R => radialSum ts R z) R) R +
        deriv (fun R => radialSum ts R z) R / R - (m : ℝ) ^ 2 / R ^ 2 * radialSum ts R z +
        deriv (fun z => deriv (fun z => radialSum ts R z) z) z = 0 := by
  have hev : (fun R => deriv (fun R => radialSum ts R z) R) =ᶠ[𝓝 R]
      fun R => radialSum (dR ts) R z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hR) fun x hx => (radialSum_dR ts hx z).deriv
  have hz : (fun z => deriv (fun z => radialSum ts R z) z) = fun z => radialSum (dz ts) R z :=
    funext fun w => (radialSum_dz ts R w).deriv
  rw [hev.deriv_eq, (radialSum_dR (dR ts) hR z).deriv, (radialSum_dR ts hR z).deriv, hz,
    (radialSum_dz (dz ts) R z).deriv]
  have h0 := radialSum_eq_zero_of_isZeroList h R z
  rw [opList, radialSum_append, radialSum_append, radialSum_append,
    radialSum_shiftR _ _ _ hR.ne', radialSum_shiftR _ _ _ hR.ne'] at h0
  rw [zpow_neg_one, zpow_neg, zpow_two] at h0
  push_cast at h0
  linear_combination h0

/-! ## Cauchy data at `R = 1` -/

/-- The value at `R = 1`: logarithmic terms vanish, `R^p = 1`. -/
@[expose] def at1 (ts : List PTerm) : List PTerm :=
  ts.map fun t => ⟨if t.i == 0 then t.c else 0, 0, 0, t.j⟩

theorem radialSum_at1 (ts : List PTerm) (z : ℝ) :
    radialSum ts 1 z = radialSum (at1 ts) 1 z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [at1, List.map_cons] at ih ⊢
    rw [radialSum_cons, radialSum_cons, ih, termVal, termVal]
    congr 1
    rcases Nat.eq_zero_or_pos t.i with hi | hi
    · simp [hi]
    · simp [hi.ne', zero_pow hi.ne']

/-- The polynomial `z^l / l!` if `b`, else `0`, negated. -/
@[expose] def negTarget (b : Bool) (l : ℕ) : List PTerm :=
  if b then [⟨-1 / (l.factorial : ℚ), 0, 0, l⟩] else []

theorem radialSum_negTarget (b : Bool) (l : ℕ) (z : ℝ) :
    radialSum (negTarget b l) 1 z = -(if b then z ^ l / l.factorial else 0) := by
  cases b <;> simp [negTarget, radialSum_cons, radialSum_nil, termVal]
  ring

/-- The Cauchy data check of a record against a label. -/
@[expose] def dataCheck (ts : List PTerm) (lab : AppLabel) : Bool :=
  isZeroList (at1 ts ++ negTarget lab.isD lab.l) &&
    isZeroList (at1 (dR ts) ++ negTarget (!lab.isD) lab.l)

theorem cauchy_of_check {ts : List PTerm} {lab : AppLabel} (h : dataCheck ts lab = true)
    (z : ℝ) :
    radialSum ts 1 z = (if lab.isD then z ^ lab.l / lab.l.factorial else 0) ∧
      deriv (fun R => radialSum ts R z) 1 =
        (if lab.isD then 0 else z ^ lab.l / lab.l.factorial) := by
  simp only [dataCheck, Bool.and_eq_true] at h
  have h1 := radialSum_eq_zero_of_isZeroList h.1 1 z
  have h2 := radialSum_eq_zero_of_isZeroList h.2 1 z
  rw [radialSum_append, ← radialSum_at1, radialSum_negTarget] at h1 h2
  rw [(radialSum_dR ts one_pos z).deriv]
  constructor
  · linarith
  · cases hD : lab.isD <;>
      simp only [hD, Bool.not_false, Bool.not_true, ite_true, ite_false,
        Bool.false_eq_true] at h2 ⊢ <;>
      linarith

/-! ## The records -/

/-- The radial factor `F_k(R, z) = Σ c R^p (log R)^i z^j` of record `k`; the paper's potential
is `Vpaper k y = trig(m_k φ) · F_k(R, z)`. -/
@[expose] def Fk (k : Fin 42) (R z : ℝ) : ℝ := radialSum (paperRec k).terms R z

theorem Vpaper_eq_Fk (k : Fin 42) (y : PlasmaLean.Fields.Space) :
    Vpaper k y = trigFn (paperRec k).cosine ((paperRec k).m * cylPhi y) * Fk k (cylR y) (y 2) :=
  rfl

/-- The combined check of record `k`: the operator and the Cauchy data. -/
@[expose] def recordCheck (k : Fin 42) : Bool :=
  isZeroList (opList (layout k).m (paperRec k).terms) && dataCheck (paperRec k).terms (layout k)

/-- **Kernel check of all 42 records.** -/
theorem recordCheck_all : ∀ k : Fin 42, recordCheck k = true := by kernel_fact

/-- **2a. Every `F_k` solves the radial equation** `F_RR + F_R/R − m_k² F/R² + F_zz = 0`
for `R > 0`. -/
theorem radial_pde (k : Fin 42) {R : ℝ} (hR : 0 < R) (z : ℝ) :
    deriv (fun R => deriv (fun R => Fk k R z) R) R + deriv (fun R => Fk k R z) R / R -
        ((paperRec k).m : ℝ) ^ 2 / R ^ 2 * Fk k R z +
        deriv (fun z => deriv (fun z => Fk k R z) z) z = 0 := by
  have h := recordCheck_all k
  simp only [recordCheck, Bool.and_eq_true] at h
  rw [(layout_eq k).2]
  exact radial_pde_of_check h.1 hR z

/-- **2b. The Cauchy value** `F_k(1, z) = z^l/l!` for `D_{m,l}` and `0` for `N_{m,l}`, with
`(D?, l)` from the printed layout. -/
theorem cauchy_value (k : Fin 42) (z : ℝ) :
    Fk k 1 z = if (layout k).isD then z ^ (layout k).l / ((layout k).l.factorial : ℝ) else 0 := by
  have h := recordCheck_all k
  simp only [recordCheck, Bool.and_eq_true] at h
  exact (cauchy_of_check h.2 z).1

/-- **2c. The Cauchy derivative** `∂_R F_k(1, z) = 0` for `D_{m,l}` and `z^l/l!` for
`N_{m,l}`. -/
theorem cauchy_deriv (k : Fin 42) (z : ℝ) :
    deriv (fun R => Fk k R z) 1 =
      if (layout k).isD then 0 else z ^ (layout k).l / ((layout k).l.factorial : ℝ) := by
  have h := recordCheck_all k
  simp only [recordCheck, Bool.and_eq_true] at h
  exact (cauchy_of_check h.2 z).2

/-- The paper's example `D_{0,1} = z` (record `0`). -/
theorem F0_eq (R z : ℝ) : Fk 0 R z = z := by
  simp [Fk, paperRec, rec0, radialSum]

/-- The paper's example `N_{2,0} = (R² − R⁻²)/4` (record `7`). -/
theorem F7_eq (R z : ℝ) : Fk 7 R z = (R ^ 2 - R ^ (-2 : ℤ)) / 4 := by
  simp [Fk, paperRec, rec7, radialSum]
  ring

/-! ## Uniqueness: the paper's construction -/

/-- **3. Uniqueness of the paper's construction.** Write `F(e^u, z) = Σ_j f_j(u) z^j/j!`. If
two families `f`, `g` (with derivatives `f'`, `g'`) solve `f_j'' − m² f_j = −e^{2u} f_{j+2}`
for all `u`, vanish for `j > N`, and have the same data `f_j(0)`, `f_j'(0)` at `u = 0`
(i.e. at `R = 1`), then `f = g`. The proof solves downward from `j = N`: once
`f_{j+2} = g_{j+2}`, the difference `(f_j − g_j, f_j' − g_j')` solves `X' = (X₂, m² X₁)` with
zero data, so it vanishes (`ODE_solution_unique_univ`). -/
theorem recurrence_unique {m N : ℕ} {f f' g g' : ℕ → ℝ → ℝ}
    (hf : ∀ j u, HasDerivAt (f j) (f' j u) u)
    (hf' : ∀ j u, HasDerivAt (f' j) ((m : ℝ) ^ 2 * f j u - exp (2 * u) * f (j + 2) u) u)
    (hfN : ∀ j, N < j → f j = 0)
    (hg : ∀ j u, HasDerivAt (g j) (g' j u) u)
    (hg' : ∀ j u, HasDerivAt (g' j) ((m : ℝ) ^ 2 * g j u - exp (2 * u) * g (j + 2) u) u)
    (hgN : ∀ j, N < j → g j = 0)
    (h0 : ∀ j, f j 0 = g j 0) (h0' : ∀ j, f' j 0 = g' j 0) :
    ∀ j, f j = g j := by
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (((m : ℝ) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have key : ∀ k j, N < j + k → f j = g j := by
    intro k
    induction k with
    | zero => intro j hj; rw [hfN j hj, hgN j hj]
    | succ k ih =>
      intro j hj
      by_cases hjk : N < j + k
      · exact ih j hjk
      have h2 : f (j + 2) = g (j + 2) := ih (j + 2) (by omega)
      set X : ℝ → ℝ × ℝ := fun u => (f j u - g j u, f' j u - g' j u)
      have hX : ∀ u, HasDerivAt X (A (X u)) u := by
        intro u
        refine ((hf j u).sub (hg j u)).prodMk ((hf' j u).sub (hg' j u)) |>.congr_deriv ?_
        simp only [A, X, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          FunLike.coe_smul, ContinuousLinearMap.coe_fst', Pi.smul_apply,
          smul_eq_mul, h2]
        ext <;> simp only
        ring
      have hzero : X = fun _ => 0 := ODE_solution_unique_univ (v := fun _ => A)
        (s := fun _ => Set.univ) (K := ‖A‖₊) (t₀ := 0)
        (fun _ => A.lipschitzWith.lipschitzOnWith) (fun u => ⟨hX u, trivial⟩)
        (fun u => ⟨by simpa using hasDerivAt_const u (0 : ℝ × ℝ), trivial⟩)
        (by simp [X, h0 j, h0' j])
      funext u
      have := congrArg Prod.fst (congrFun hzero u)
      simpa [X, sub_eq_zero] using this
  exact fun j => key (N + 1) j (by omega)

/-! ## Table 1 -/

/-- **Table 1 of the paper as printed**: `(k, V_k, a_k)` for the 33 nonzero coefficients
(transcribed from the LaTeX table `coeff` of the paper). -/
@[expose] def table1 : List (ℕ × AppLabel × ℚ) := [
  ⟨0, ⟨true, 0, true, 1⟩, -239435599/10000000000⟩,
  ⟨6, ⟨false, 2, true, 0⟩, 199352111/10000000000⟩,
  ⟨7, ⟨false, 2, false, 0⟩, -565739373/10000000000⟩,
  ⟨8, ⟨true, 2, true, 1⟩, -64051279/1000000000⟩,
  ⟨9, ⟨true, 2, false, 1⟩, 4410036771/10000000000⟩,
  ⟨10, ⟨false, 2, true, 2⟩, -3237846953/10000000000⟩,
  ⟨11, ⟨false, 2, false, 2⟩, -1286529877/156250000⟩,
  ⟨12, ⟨true, 2, true, 3⟩, -41372400157/10000000000⟩,
  ⟨13, ⟨true, 2, false, 3⟩, 902402903183/10000000000⟩,
  ⟨18, ⟨false, 4, true, 0⟩, -2219489/2000000000⟩,
  ⟨19, ⟨false, 4, false, 0⟩, 6978069/2500000000⟩,
  ⟨20, ⟨true, 4, true, 1⟩, 42177357/10000000000⟩,
  ⟨21, ⟨true, 4, false, 1⟩, -5538220603/10000000000⟩,
  ⟨22, ⟨false, 4, true, 2⟩, 6330042051/10000000000⟩,
  ⟨23, ⟨false, 4, false, 2⟩, -8543801147/2500000000⟩,
  ⟨24, ⟨true, 4, true, 3⟩, -3052808923/1000000000⟩,
  ⟨25, ⟨true, 4, false, 3⟩, 2041841420619/10000000000⟩,
  ⟨26, ⟨false, 4, true, 4⟩, -1199444635423/10000000000⟩,
  ⟨27, ⟨false, 4, false, 4⟩, 12009612511883/5000000000⟩,
  ⟨28, ⟨true, 4, true, 5⟩, 4065874797181/2000000000⟩,
  ⟨29, ⟨true, 4, false, 5⟩, 7988650362879/1000000000⟩,
  ⟨30, ⟨false, 6, true, 0⟩, 202167/2000000000⟩,
  ⟨31, ⟨false, 6, false, 0⟩, 8410341/2000000000⟩,
  ⟨32, ⟨true, 6, true, 1⟩, 528099/125000000⟩,
  ⟨33, ⟨true, 6, false, 1⟩, 81085791/1250000000⟩,
  ⟨34, ⟨false, 6, true, 2⟩, -350247441/5000000000⟩,
  ⟨35, ⟨false, 6, false, 2⟩, -37916263571/10000000000⟩,
  ⟨36, ⟨true, 6, true, 3⟩, -30981566187/10000000000⟩,
  ⟨37, ⟨true, 6, false, 3⟩, 837574705663/10000000000⟩,
  ⟨38, ⟨false, 6, true, 4⟩, 58965463131/10000000000⟩,
  ⟨39, ⟨false, 6, false, 4⟩, 36480926017771/10000000000⟩,
  ⟨40, ⟨true, 6, true, 5⟩, 4645856651629/5000000000⟩,
  ⟨41, ⟨true, 6, false, 5⟩, -319413875352841/10000000000⟩]

/-- The coefficient of `k` in Table 1 (`0` if absent). -/
@[expose] def table1A (k : ℕ) : ℚ := ((table1.find? fun e => e.1 == k).map fun e => e.2.2).getD 0

/-- The row checks: `k < 42`, the label is the layout, the coefficient is nonzero, and the
indices increase strictly. -/
@[expose] def table1RowCheck : Bool :=
  table1.length == 33 &&
    table1.all (fun e => e.1 < 42 && (layoutN e.1).eqb e.2.1 && e.2.2 != 0) &&
    ((table1.map fun e => e.1).zip ((table1.map fun e => e.1).drop 1)).all fun p => p.1 < p.2

theorem table1RowCheck_eq : table1RowCheck = true := by kernel_fact

/-- **4a. Table 1 is exactly the nonzero `a_k`**: `paperA k` is the table entry for `k`, and
zero if `k` is not in the table. -/
theorem paperA_eq_table1 : ∀ k : Fin 42, paperA k = table1A k := by kernel_fact

/-- **4b. Table 1 has 33 rows with distinct `k < 42`, nonzero coefficients, and the printed
labels are the layout** (whose `cos?`, `m` are the records', `layout_eq`, and whose `D?`, `l`
give the records' Cauchy data, `cauchy_value`, `cauchy_deriv`). -/
theorem table1_labels : table1.length = 33 ∧
    ∀ e ∈ table1, e.1 < 42 ∧ layoutN e.1 = e.2.1 ∧ e.2.2 ≠ 0 := by
  have h := table1RowCheck_eq
  simp only [table1RowCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.1.1, fun e he => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.1.2 e he
  exact ⟨h1, AppLabel.eq_of_eqb h2, h3⟩

end PlasmaLean.Design.DommaschkQA2R
