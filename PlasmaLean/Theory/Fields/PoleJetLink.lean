/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.LinearizedBridge
public import PlasmaLean.Theory.Fields.PoleJetForms
public import Mathlib.Data.List.GetD

/-!
# The pole jets of polynomials (link (B) of Q-40)

The pole chart `J f (u) = f((1+u)/2, (1−u)/(2i), 1)` is the restriction of a polynomial to the
complex line `w = x + i y = 1`, `w̄ = x − i y = u`, `z = 1`. It is a ring homomorphism, and by the
chain rule `2 (J f)' = J ((∂ₓ + i ∂_y) f)`. If `f` satisfies Euler's identity with degree `D` and
the mode identity `(x ∂_y − y ∂ₓ) f = i μ f`, then also
`J ((∂ₓ − i ∂_y) f) = 2 (μ J f + u (J f)')` and `J (∂_z f) = (D − μ) J f − 2 u (J f)'`.
These are the rules of the pole-jet pipeline (`PoleJet`).

Part of Q-40 (N-219).
-/

open MvPolynomial
open scoped Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Fields.NullCone (hgradR gradR qV pV wV detV)
open Matrix

local notation "d" => Polynomial.derivative

/-- Complex polynomials in `x, y, z`. -/
abbrev CP := MvPolynomial (Fin 3) ℂ

/-- The pole chart `(x, y, z) = ((1+u)/2, i (u−1)/2, 1)`. -/
def jv : Fin 3 → ℂ[X] :=
  ![Polynomial.C (1 / 2) * (1 + Polynomial.X), Polynomial.C (Complex.I / 2) * (Polynomial.X - 1), 1]

/-- The pole jet `J f (u) = f((1+u)/2, i (u−1)/2, 1)`. -/
abbrev J (f : CP) : ℂ[X] := MvPolynomial.aeval jv f

/-- **Chain rule** for the pole chart. -/
theorem derivative_J (f : CP) : d (J f) = ∑ i, J (pderiv i f) * d (jv i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, ← Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
      smul_eq_mul, pderiv_X, map_add] at hp ⊢
    rw [hp, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp <;> ring

theorem eval_derivative_J (f : CP) (t : ℂ) :
    (d (J f)).eval t = (J (pderiv 0 f)).eval t / 2 + Complex.I / 2 * (J (pderiv 1 f)).eval t := by
  rw [derivative_J, Fin.sum_univ_three]
  simp [jv]
  ring

theorem eval_J_X (t : ℂ) :
    (J (X 0)).eval t = (1 + t) / 2 ∧ (J (X 1)).eval t = Complex.I / 2 * (t - 1) ∧
      (J (X 2)).eval t = 1 := by
  simp [jv]
  ring

/-- Euler's operator `x · ∇`. -/
def eulerOp (f : CP) : CP := ∑ i, X i * pderiv i f

/-- The rotation generator about the `z`-axis, `x ∂_y − y ∂ₓ`. -/
def rotOp (f : CP) : CP := X 0 * pderiv 1 f - X 1 * pderiv 0 f

/-- Degree `D` (Euler's identity) and azimuthal mode `μ` (`rotOp f = i μ f`). -/
structure DM (D μ : ℂ) (f : CP) : Prop where
  euler : eulerOp f = C D * f
  rot : rotOp f = C (Complex.I * μ) * f

/-- `(∂ₓ + i ∂_y) f`, twice `∂_w̄ f`. -/
def dP (f : CP) : CP := pderiv 0 f + C Complex.I * pderiv 1 f

/-- `(∂ₓ − i ∂_y) f`, twice `∂_w f`. -/
def dM (f : CP) : CP := pderiv 0 f - C Complex.I * pderiv 1 f

theorem J_dP (f : CP) : J (dP f) = 2 * d (J f) := by
  apply Polynomial.funext; intro t
  rw [Polynomial.eval_mul, eval_derivative_J]
  simp [dP]
  ring

theorem J_dM {D μ : ℂ} {f : CP} (h : DM D μ f) :
    J (dM f) = 2 * (Polynomial.C μ * J f + Polynomial.X * d (J f)) := by
  apply Polynomial.funext; intro t
  have hr := congrArg (fun g => (J g).eval t) h.rot
  obtain ⟨h0, h1, -⟩ := eval_J_X t
  simp only [rotOp, map_sub, map_mul, Polynomial.eval_sub, Polynomial.eval_mul, h0, h1,
    MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at hr
  simp only [dM, map_sub, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, eval_derivative_J, Polynomial.eval_ofNat]
  linear_combination (-2 * Complex.I) * hr +
    ((1 - t) * (J (pderiv 0 f)).eval t - 2 * μ * (J f).eval t) * Complex.I_sq

theorem J_dz {D μ : ℂ} {f : CP} (h : DM D μ f) :
    J (pderiv 2 f) = Polynomial.C (D - μ) * J f - 2 * Polynomial.X * d (J f) := by
  apply Polynomial.funext; intro t
  have hr := congrArg (fun g => (J g).eval t) h.rot
  have he := congrArg (fun g => (J g).eval t) h.euler
  obtain ⟨h0, h1, h2⟩ := eval_J_X t
  simp only [rotOp, map_sub, map_mul, Polynomial.eval_sub, Polynomial.eval_mul, h0, h1,
    MvPolynomial.aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at hr
  simp only [eulerOp, Fin.sum_univ_three, map_add, map_mul, Polynomial.eval_add,
    Polynomial.eval_mul, h0, h1, h2, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
    Polynomial.eval_C, Algebra.algebraMap_self, RingHom.id_apply] at he
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    eval_derivative_J, Polynomial.eval_ofNat]
  linear_combination he + Complex.I * hr +
    (μ * (J f).eval t + (t - 1) * (J (pderiv 0 f)).eval t / 2) * Complex.I_sq

/-! ## Degree and mode -/

section DMsec

theorem eulerOp_add (f g : CP) : eulerOp (f + g) = eulerOp f + eulerOp g := by
  simp [eulerOp, mul_add, Finset.sum_add_distrib]

theorem eulerOp_C_mul (c : ℂ) (f : CP) : eulerOp (C c * f) = C c * eulerOp f := by
  simp only [eulerOp, pderiv_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eulerOp_mul (f g : CP) : eulerOp (f * g) = f * eulerOp g + g * eulerOp f := by
  simp only [eulerOp, Derivation.leibniz, smul_eq_mul, Fin.sum_univ_three]; ring

theorem eulerOp_sub (f g : CP) : eulerOp (f - g) = eulerOp f - eulerOp g := by
  simp [eulerOp, mul_sub, Finset.sum_sub_distrib]

theorem rotOp_sub (f g : CP) : rotOp (f - g) = rotOp f - rotOp g := by
  simp only [rotOp, map_sub]; ring

theorem rotOp_add (f g : CP) : rotOp (f + g) = rotOp f + rotOp g := by
  simp only [rotOp, map_add]; ring

theorem rotOp_C_mul (c : ℂ) (f : CP) : rotOp (C c * f) = C c * rotOp f := by
  simp only [rotOp, pderiv_C_mul]; ring

theorem rotOp_mul (f g : CP) : rotOp (f * g) = f * rotOp g + g * rotOp f := by
  simp only [rotOp, Derivation.leibniz, smul_eq_mul]; ring

theorem euler_pderiv (i : Fin 3) (f : CP) :
    eulerOp (pderiv i f) = pderiv i (eulerOp f) - pderiv i f := by
  simp only [eulerOp, Fin.sum_univ_three]
  fin_cases i <;> simp [pderiv_comm (0 : Fin 3) 1 f, pderiv_comm (0 : Fin 3) 2 f,
    pderiv_comm (1 : Fin 3) 2 f] <;> ring

theorem rot_pderiv0 (f : CP) : rotOp (pderiv 0 f) = pderiv 0 (rotOp f) - pderiv 1 f := by
  simp [rotOp, Derivation.leibniz, pderiv_X, pderiv_comm (1 : Fin 3) 0 f]
  ring

theorem rot_pderiv1 (f : CP) : rotOp (pderiv 1 f) = pderiv 1 (rotOp f) + pderiv 0 f := by
  simp [rotOp, Derivation.leibniz, pderiv_X, pderiv_comm (0 : Fin 3) 1 f]
  ring

theorem rot_pderiv2 (f : CP) : rotOp (pderiv 2 f) = pderiv 2 (rotOp f) := by
  simp [rotOp, Derivation.leibniz, pderiv_X, pderiv_comm (0 : Fin 3) 2 f,
    pderiv_comm (1 : Fin 3) 2 f]

theorem CI_sq : (C Complex.I : CP) * C Complex.I = -1 := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]

variable {D μ D' μ' : ℂ} {f g : CP}

theorem DM.zero : DM D μ (0 : CP) := ⟨by simp [eulerOp], by simp [rotOp]⟩

theorem DM.add (hf : DM D μ f) (hg : DM D μ g) : DM D μ (f + g) :=
  ⟨by rw [eulerOp_add, hf.euler, hg.euler]; ring, by rw [rotOp_add, hf.rot, hg.rot]; ring⟩

theorem DM.C_mul (c : ℂ) (hf : DM D μ f) : DM D μ (C c * f) :=
  ⟨by rw [eulerOp_C_mul, hf.euler]; ring, by rw [rotOp_C_mul, hf.rot]; ring⟩

theorem DM.sub (hf : DM D μ f) (hg : DM D μ g) : DM D μ (f - g) := by
  have := hf.add ((hg.C_mul (-1)))
  simpa [map_neg, sub_eq_add_neg] using this

theorem DM.mul (hf : DM D μ f) (hg : DM D' μ' g) : DM (D + D') (μ + μ') (f * g) :=
  ⟨by rw [eulerOp_mul, hf.euler, hg.euler, map_add]; ring,
    by rw [rotOp_mul, hf.rot, hg.rot, mul_add, map_add]; ring⟩

theorem DM.pow (hf : DM D μ f) (n : ℕ) : DM (n * D) (n * μ) (f ^ n) := by
  induction n with
  | zero => exact ⟨by simp [eulerOp], by simp [rotOp]⟩
  | succ n ih =>
    have := ih.mul hf
    rw [pow_succ]; convert this using 2 <;> push_cast <;> ring

theorem DM.dP (hf : DM D μ f) : DM (D - 1) (μ + 1) (dP f) := by
  constructor
  · simp only [PoleJet.dP, eulerOp_add, eulerOp_C_mul, euler_pderiv, hf.euler, pderiv_C_mul,
      map_sub, map_one]
    ring
  · simp only [PoleJet.dP, rotOp_add, rotOp_C_mul, rot_pderiv0, rot_pderiv1, hf.rot,
      pderiv_C_mul, map_mul, mul_assoc, map_add, map_one]
    linear_combination (-pderiv 1 f) * CI_sq

theorem DM.dM (hf : DM D μ f) : DM (D - 1) (μ - 1) (dM f) := by
  constructor
  · simp only [PoleJet.dM, eulerOp_sub, eulerOp_C_mul, euler_pderiv, hf.euler, pderiv_C_mul,
      map_sub, map_one]
    ring
  · simp only [PoleJet.dM, rotOp_sub, rotOp_C_mul, rot_pderiv0, rot_pderiv1, hf.rot,
      pderiv_C_mul, map_mul, mul_assoc, map_sub, map_one]
    linear_combination (-pderiv 1 f) * CI_sq

theorem DM.dz (hf : DM D μ f) : DM (D - 1) μ (pderiv 2 f) := by
  constructor
  · rw [euler_pderiv, hf.euler, pderiv_C_mul, map_sub, map_one]; ring
  · rw [rot_pderiv2, hf.rot, pderiv_C_mul]

theorem DM_wp : DM 1 1 (X 0 + C Complex.I * X 1 : CP) := by
  constructor
  · simp [eulerOp, Fin.sum_univ_three, pderiv_X, Pi.single_apply]; ring
  · simp [rotOp, pderiv_X]
    linear_combination (-(X 1 : CP)) * CI_sq

theorem DM_wm : DM 1 (-1) (X 0 - C Complex.I * X 1 : CP) := by
  constructor
  · simp [eulerOp, Fin.sum_univ_three, pderiv_X, Pi.single_apply]; ring
  · simp [rotOp, pderiv_X]
    linear_combination (-(X 1 : CP)) * CI_sq

theorem DM_z : DM 1 0 (X 2 : CP) := by
  constructor
  · simp [eulerOp, pderiv_X, Pi.single_apply]
  · simp [rotOp, pderiv_X]

theorem DM_normSq : DM 2 0 (normSq (Fin 3) ℂ) := by
  constructor
  · simp [eulerOp, normSq_def, Fin.sum_univ_three, pderiv_X, Pi.single_apply, map_ofNat]; ring
  · simp [rotOp, normSq_def, Fin.sum_univ_three, pderiv_X]; ring

end DMsec

/-! ## Families over `ℂ[τ]`: base part and `τ`-part -/

section Fam

/-- Polynomials in `x, y, z` with coefficients in `ℂ[τ]`. -/
abbrev CQ := MvPolynomial (Fin 3) ℂ[X]

/-- The base part (`τ = 0`). -/
def fst : CQ →+* CP := MvPolynomial.map (Polynomial.evalRingHom 0)

/-- The `τ`-linear part. -/
def snd (F : CQ) : CP := ∑ m ∈ F.support, monomial m ((F.coeff m).coeff 1)

theorem coeff_fst (m : Fin 3 →₀ ℕ) (F : CQ) : (fst F).coeff m = (F.coeff m).coeff 0 := by
  simp [fst, MvPolynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]

theorem coeff_snd (m : Fin 3 →₀ ℕ) (F : CQ) : (snd F).coeff m = (F.coeff m).coeff 1 := by
  rw [snd, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Polynomial.coeff_zero]

theorem coeff_one_mul (a b : ℂ[X]) :
    (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem snd_add (F G : CQ) : snd (F + G) = snd F + snd G := by
  ext m; simp [coeff_snd]

theorem snd_mul (F G : CQ) : snd (F * G) = fst F * snd G + snd F * fst G := by
  ext m
  rw [coeff_snd, MvPolynomial.coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_one_mul, Finset.sum_add_distrib]
  simp [MvPolynomial.coeff_mul, coeff_fst, coeff_snd]

theorem snd_C (a : ℂ[X]) : snd (C a) = C (a.coeff 1) := by
  ext m; simp only [coeff_snd, MvPolynomial.coeff_C]; split_ifs <;> simp

theorem fst_C (a : ℂ[X]) : fst (C a) = C (a.coeff 0) := by
  simp [fst, Polynomial.coeff_zero_eq_eval_zero]

theorem snd_X (i : Fin 3) : snd (X i) = 0 := by
  ext m; rw [coeff_snd, MvPolynomial.coeff_X]; split_ifs <;> simp [Polynomial.coeff_one]

theorem snd_zero : snd 0 = 0 := by simp [snd]

theorem snd_one : snd 1 = 0 := by rw [← C_1, snd_C, Polynomial.coeff_one]; simp

theorem fst_X (i : Fin 3) : fst (X i) = X i := by simp [fst]

theorem snd_C_mul (a : ℂ[X]) (F : CQ) :
    snd (C a * F) = C (a.coeff 0) * snd F + C (a.coeff 1) * fst F := by
  rw [snd_mul, snd_C, fst_C]

theorem snd_pderiv (i : Fin 3) (F : CQ) : snd (pderiv i F) = pderiv i (snd F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [snd_C, snd_zero]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq]
  | mul_X p j hp =>
    simp only [Derivation.leibniz, smul_eq_mul, snd_add, snd_mul, snd_X, fst_X, pderiv_X, hp,
      map_add]
    by_cases h : i = j
    · subst h; simp [snd_one]
    · simp [Ne.symm h, snd_zero]

theorem fst_pderiv (i : Fin 3) (F : CQ) : fst (pderiv i F) = pderiv i (fst F) := by
  simp [fst, pderiv_map]

theorem fst_map (f : CP) : fst (map Polynomial.C f) = f := by
  rw [fst, MvPolynomial.map_map]
  have : (Polynomial.evalRingHom 0).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
  rw [this, MvPolynomial.map_id]

theorem snd_map (f : CP) : snd (map Polynomial.C f) = 0 := by
  ext m; simp [coeff_snd, MvPolynomial.coeff_map]

end Fam

/-! ## Coefficient lists -/

section Lists

/-- The ring operations on `ℂ`. -/
abbrev oC : Ops ℂ := ringOps ℂ

/-- The list `p` agrees with `φ` below order `A`. -/
def LR (A : ℕ) (p : List ℂ) (φ : ℂ[X]) : Prop := ∀ n < A, oC.cf p n = φ.coeff n

theorem cf_eq (p : List ℂ) (n : ℕ) : oC.cf p n = p.getD n 0 := by
  simp [Ops.cf, ringOps]

theorem sum_eq (l : List ℂ) : oC.sum l = l.sum := by
  induction l with
  | nil => simp [Ops.sum, ringOps]
  | cons a l ih => simp only [Ops.sum, List.foldr_cons, List.sum_cons] at ih ⊢; rw [ih]; rfl

theorem list_sum_range (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem getD_map_range (T n : ℕ) (f : ℕ → ℂ) (h : n < T) :
    ((List.range T).map f).getD n 0 = f n := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem getD_map_range_ge (T n : ℕ) (f : ℕ → ℂ) (h : T ≤ n) :
    ((List.range T).map f).getD n 0 = 0 :=
  List.getD_eq_default _ _ (by simpa using h)

theorem len_conv (T : ℕ) (p q : List ℂ) : (oC.conv T p q).length = T := by simp [Ops.conv]
theorem len_dvt (T : ℕ) (p : List ℂ) : (oC.dvt T p).length = T := by simp [Ops.dvt]
theorem len_udvt (T : ℕ) (p : List ℂ) : (oC.udvt T p).length = T := by simp [Ops.udvt]
theorem len_smulL (c : ℂ) (p : List ℂ) : (oC.smulL c p).length = p.length := by simp [Ops.smulL]
theorem len_addL (p q : List ℂ) : (oC.addL p q).length = min p.length q.length := by
  simp [Ops.addL]

theorem cf_smulL (c : ℂ) (p : List ℂ) (n : ℕ) : oC.cf (oC.smulL c p) n = c * oC.cf p n := by
  rw [cf_eq, cf_eq, Ops.smulL]
  by_cases h : n < p.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h]; simp [ringOps]
  · push Not at h
    rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h, mul_zero]

theorem cf_addL (p q : List ℂ) (n : ℕ) (hp : n < p.length) (hq : n < q.length) :
    oC.cf (oC.addL p q) n = oC.cf p n + oC.cf q n := by
  rw [cf_eq, cf_eq, cf_eq, Ops.addL, List.getD_eq_getElem _ _ (by simp [hp, hq]),
    List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
  simp [ringOps]

theorem cf_addL_nil (q : List ℂ) (n : ℕ) : oC.cf (oC.addL [] q) n = 0 := by
  simp [cf_eq, Ops.addL]

theorem cf_nil (n : ℕ) : oC.cf [] n = 0 := by simp [cf_eq]

theorem LR_nil {A : ℕ} {φ : ℂ[X]} (h : LR A [] φ) {n : ℕ} (hn : n < A) : φ.coeff n = 0 := by
  rw [← h n hn, cf_nil]

theorem LR_conv {A T : ℕ} {p q : List ℂ} {φ ψ : ℂ[X]} (hp : LR A p φ) (hq : LR A q ψ)
    (hA : A ≤ T) : LR A (oC.conv T p q) (φ * ψ) := by
  intro n hn
  rw [cf_eq, Ops.conv, getD_map_range _ _ _ (by omega), sum_eq, list_sum_range,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  change oC.cf p i * oC.cf q (n - i) = _
  rw [hp i (by omega), hq (n - i) (by omega)]

theorem LR_dvt {A T : ℕ} {p : List ℂ} {φ : ℂ[X]} (hp : LR A p φ) (hA : A ≤ T) :
    LR (A - 1) (oC.dvt T p) (Polynomial.derivative φ) := by
  intro n hn
  rw [cf_eq, Ops.dvt, getD_map_range _ _ _ (by omega), Polynomial.coeff_derivative,
    ← hp (n + 1) (by omega)]
  simp [ringOps]; ring

theorem LR_udvt {A T : ℕ} {p : List ℂ} {φ : ℂ[X]} (hp : LR A p φ) (hA : A ≤ T) :
    LR A (oC.udvt T p) (Polynomial.X * Polynomial.derivative φ) := by
  intro n hn
  rw [cf_eq, Ops.udvt, getD_map_range _ _ _ (by omega)]
  rcases n with _ | n
  · simp [ringOps]
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ← hp (n + 1) hn]
    simp [ringOps]; ring

theorem LR_smulL {A : ℕ} {p : List ℂ} {φ : ℂ[X]} (c : ℂ) (hp : LR A p φ) :
    LR A (oC.smulL c p) (Polynomial.C c * φ) := by
  intro n hn; rw [cf_smulL, hp n hn, Polynomial.coeff_C_mul]

theorem LR_addL {A : ℕ} {p q : List ℂ} {φ ψ : ℂ[X]} (hp : LR A p φ) (hq : LR A q ψ)
    (hlp : A ≤ p.length) (hlq : A ≤ q.length) : LR A (oC.addL p q) (φ + ψ) := by
  intro n hn; rw [cf_addL _ _ _ (by omega) (by omega), hp n hn, hq n hn, Polynomial.coeff_add]

theorem LR.congr_right {A : ℕ} {p : List ℂ} {φ ψ : ℂ[X]} (h : LR A p φ) (e : φ = ψ) :
    LR A p ψ := e ▸ h

theorem LR_mono {A B : ℕ} {p : List ℂ} {φ : ℂ[X]} (hp : LR A p φ) (h : B ≤ A) : LR B p φ :=
  fun n hn => hp n (by omega)

theorem coeff_X_derivative (φ : ℂ[X]) (n : ℕ) :
    (Polynomial.X * Polynomial.derivative φ).coeff n = n * φ.coeff n := by
  rcases n with _ | n
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

/-- The list of `c φ + u φ'` (the `∂_w` rule). -/
theorem LR_dwL {A T : ℕ} {p : List ℂ} {φ : ℂ[X]} (c : ℂ) (hp : LR A p φ)
    (hl : p.length = T ∨ p = []) (hA : A ≤ T) :
    LR A (oC.addL (oC.smulL c p) (oC.udvt T p))
      (Polynomial.C c * φ + Polynomial.X * Polynomial.derivative φ) := by
  rcases hl with hl | rfl
  · exact LR_addL (LR_smulL c hp) (LR_udvt hp hA) (by rw [len_smulL]; omega)
      (by rw [len_udvt]; omega)
  · intro n hn
    have := LR_nil hp hn
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_X_derivative, this]
    simp [cf_eq, Ops.addL, Ops.smulL]

/-- The list of `c φ + c' u φ'` (the `∂_z` rule). -/
theorem LR_dzL {A T : ℕ} {p : List ℂ} {φ : ℂ[X]} (c c' : ℂ) (hp : LR A p φ)
    (hl : p.length = T ∨ p = []) (hA : A ≤ T) :
    LR A (oC.addL (oC.smulL c p) (oC.smulL c' (oC.udvt T p)))
      (Polynomial.C c * φ + Polynomial.C c' * (Polynomial.X * Polynomial.derivative φ)) := by
  rcases hl with hl | rfl
  · exact LR_addL (LR_smulL c hp) (LR_smulL c' (LR_udvt hp hA)) (by rw [len_smulL]; omega)
      (by rw [len_smulL, len_udvt]; omega)
  · intro n hn
    have := LR_nil hp hn
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_X_derivative,
      this]
    simp [cf_eq, Ops.addL, Ops.smulL]

theorem LR_const {A : ℕ} (p : List ℂ) (φ : ℂ[X]) (h : ∀ n, oC.cf p n = φ.coeff n) : LR A p φ :=
  fun n _ => h n

end Lists

/-! ## The semantic relation -/

section Sem

variable (P : Par ℂ)

/-- A dual jet `f` represents the family `F` below order `A`: the base and `τ` lists are the
pole jets of the base and `τ`-parts, which have the stated degrees and modes. -/
structure SJ (A : ℕ) (f : DJ ℂ) (F : CQ) : Prop where
  la : LR A f.a (J (fst F))
  lb : LR A f.b (J (snd F))
  da : DM f.D f.μ (fst F)
  db : DM (f.D - P.j) (f.μ + P.k) (snd F)

/-- Lists of length `T` or empty. -/
def Ok (f : DJ ℂ) : Prop := (f.a.length = P.T ∨ f.a = []) ∧ (f.b.length = P.T ∨ f.b = [])

/-- Lists of length exactly `T`. -/
def Full (f : DJ ℂ) : Prop := f.a.length = P.T ∧ f.b.length = P.T

variable {P}

theorem Full.ok {f : DJ ℂ} (h : Full P f) : Ok P f := ⟨Or.inl h.1, Or.inl h.2⟩

theorem DM.congr {D μ D' μ' : ℂ} {f : CP} (h : DM D μ f) (hD : D = D') (hμ : μ = μ') :
    DM D' μ' f := hD ▸ hμ ▸ h

theorem SJ.congr {A : ℕ} {f : DJ ℂ} {F G : CQ} (h : SJ P A f F) (e : F = G) : SJ P A f G :=
  e ▸ h

theorem oC_add (a b : ℂ) : oC.add a b = a + b := rfl
theorem oC_mul (a b : ℂ) : oC.mul a b = a * b := rfl
theorem oC_int (c : ℤ) : oC.int c = c := rfl
theorem oC_sub (a b : ℂ) : oC.sub a b = a - b := by simp [Ops.sub, ringOps, sub_eq_add_neg]

theorem J_C (c : ℂ) (f : CP) : J (C c * f) = Polynomial.C c * J f := by simp

theorem fst_CC (c : ℂ) (F : CQ) : fst (C (Polynomial.C c) * F) = C c * fst F := by
  rw [map_mul, fst_C, Polynomial.coeff_C_zero]

theorem snd_CC (c : ℂ) (F : CQ) : snd (C (Polynomial.C c) * F) = C c * snd F := by
  rw [snd_C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_C_of_ne_zero one_ne_zero]; simp

variable {A : ℕ} {f g : DJ ℂ} {F G : CQ}

theorem sj_mul (hf : SJ P A f F) (hg : SJ P A g G) (hA : A ≤ P.T) :
    SJ P A (mul oC P f g) (F * G) := by
  constructor
  · simp only [mul, map_mul]; exact LR_conv hf.la hg.la hA
  · simp only [mul, snd_mul, map_add, map_mul]
    exact LR_addL (LR_conv hf.la hg.lb hA) (LR_conv hf.lb hg.la hA) (by rw [len_conv]; exact hA)
      (by rw [len_conv]; exact hA)
  · simp only [mul, map_mul, oC_add]; exact hf.da.mul hg.da
  · simp only [mul, snd_mul, oC_add]
    exact ((hf.da.mul hg.db).congr (by ring) (by ring)).add
      ((hf.db.mul hg.da).congr (by ring) (by ring))

theorem full_mul : Full P (mul oC P f g) := by
  simp [Full, mul, len_conv, len_addL]

theorem sj_add (hf : SJ P A f F) (hg : SJ P A g G) (hff : Full P f) (hgf : Full P g)
    (hA : A ≤ P.T) (hD : g.D = f.D) (hμ : g.μ = f.μ) : SJ P A (add oC f g) (F + G) := by
  constructor
  · simp only [add, map_add]
    exact LR_addL hf.la hg.la (by rw [hff.1]; exact hA) (by rw [hgf.1]; exact hA)
  · simp only [add, snd_add, map_add]
    exact LR_addL hf.lb hg.lb (by rw [hff.2]; exact hA) (by rw [hgf.2]; exact hA)
  · simp only [add, map_add]; exact hf.da.add (hg.da.congr hD hμ)
  · simp only [add, snd_add]; exact hf.db.add (hg.db.congr (by rw [hD]) (by rw [hμ]))

theorem full_add (hff : Full P f) (hgf : Full P g) : Full P (add oC f g) := by
  simp [Full, add, len_addL, hff.1, hff.2, hgf.1, hgf.2]

theorem sj_scal (c : ℂ) (hf : SJ P A f F) : SJ P A (scal oC c f) (C (Polynomial.C c) * F) := by
  constructor
  · simp only [scal, fst_CC, J_C]; exact LR_smulL c hf.la
  · simp only [scal, snd_CC, J_C]; exact LR_smulL c hf.lb
  · simp only [scal, fst_CC]; exact hf.da.C_mul c
  · simp only [scal, snd_CC]; exact hf.db.C_mul c

theorem full_scal (c : ℂ) (hff : Full P f) : Full P (scal oC c f) := by
  simp [Full, scal, len_smulL, hff.1, hff.2]

/-- `i` in `CQ`. -/
abbrev CIq : CQ := C (Polynomial.C Complex.I)

theorem CIq_sq : CIq * CIq = -1 := by
  rw [← map_mul, ← map_mul, Complex.I_mul_I, map_neg, map_neg, map_one, map_one]

theorem fst_dP (F : CQ) : fst (pderiv 0 F + CIq * pderiv 1 F) = dP (fst F) := by
  simp [PoleJet.dP, fst_CC, fst_pderiv]

theorem snd_dP (F : CQ) : snd (pderiv 0 F + CIq * pderiv 1 F) = dP (snd F) := by
  simp [PoleJet.dP, snd_add, snd_CC, snd_pderiv]

theorem fst_dM (F : CQ) : fst (pderiv 0 F - CIq * pderiv 1 F) = dM (fst F) := by
  simp [PoleJet.dM, fst_CC, fst_pderiv]

theorem snd_dM (F : CQ) : snd (pderiv 0 F - CIq * pderiv 1 F) = dM (snd F) := by
  rw [sub_eq_add_neg, ← neg_mul CIq _, ← map_neg, ← Polynomial.C_neg, snd_add, snd_CC, snd_pderiv,
    snd_pderiv, PoleJet.dM]
  simp [sub_eq_add_neg]

theorem two_eq_C : (2 : ℂ[X]) = Polynomial.C ((2 : ℤ) : ℂ) := by
  rw [Int.cast_ofNat, map_ofNat]

theorem sj_gP (hf : SJ P A f F) (hA : A ≤ P.T) :
    SJ P (A - 1) (scal oC (oC.int 2) (dwb oC P f)) (pderiv 0 F + CIq * pderiv 1 F) := by
  constructor
  · simp only [scal, dwb, fst_dP, J_dP, two_eq_C]; exact LR_smulL _ (LR_dvt hf.la hA)
  · simp only [scal, dwb, snd_dP, J_dP, two_eq_C]; exact LR_smulL _ (LR_dvt hf.lb hA)
  · simp only [scal, dwb, fst_dP, oC_sub, oC_add, oC_int]
    exact (hf.da.dP.congr (by simp) (by simp))
  · simp only [scal, dwb, snd_dP, oC_sub, oC_add, oC_int]
    exact (hf.db.dP.congr (by push_cast; ring) (by push_cast; ring))

theorem sj_gM (hf : SJ P A f F) (hok : Ok P f) (hA : A ≤ P.T) (h1 : 1 ≤ A) :
    SJ P (A - 1) (scal oC (oC.int 2) (dw oC P f)) (pderiv 0 F - CIq * pderiv 1 F) := by
  constructor
  · simp only [scal, dw, fst_dM, J_dM hf.da, two_eq_C]
    exact LR_mono (LR_smulL _ (LR_dwL _ hf.la hok.1 hA)) (by omega)
  · simp only [scal, dw, snd_dM, J_dM hf.db, two_eq_C]
    exact LR_mono (LR_smulL _ (LR_dwL _ hf.lb hok.2 hA)) (by omega)
  · simp only [scal, dw, fst_dM, oC_sub, oC_int]
    exact (hf.da.dM.congr (by simp) (by simp))
  · simp only [scal, dw, snd_dM, oC_sub, oC_add, oC_int]
    exact (hf.db.dM.congr (by push_cast; ring) (by push_cast; ring))

theorem sj_gz (hf : SJ P A f F) (hok : Ok P f) (hA : A ≤ P.T) (h1 : 1 ≤ A) :
    SJ P (A - 1) (dz oC P f) (pderiv 2 F) := by
  constructor
  · simp only [dz, fst_pderiv, J_dz hf.da, oC_sub, oC_int]
    refine LR_mono ((LR_dzL _ _ hf.la hok.1 hA).congr_right ?_) (by omega)
    simp [Polynomial.C_neg, map_ofNat Polynomial.C 2]; ring
  · simp only [dz, snd_pderiv, J_dz hf.db, oC_sub, oC_add, oC_int]
    refine LR_mono ((LR_dzL _ _ hf.lb hok.2 hA).congr_right ?_) (by omega)
    simp [Polynomial.C_neg, map_ofNat Polynomial.C 2]; ring
  · simp only [dz, fst_pderiv, oC_sub, oC_int]
    exact (hf.da.dz.congr (by simp) rfl)
  · simp only [dz, snd_pderiv, oC_sub, oC_int]
    exact (hf.db.dz.congr (by push_cast; ring) rfl)

theorem SJ.mono {A B : ℕ} {f : DJ ℂ} {F : CQ} (h : SJ P A f F) (hB : B ≤ A) : SJ P B f F :=
  ⟨LR_mono h.la hB, LR_mono h.lb hB, h.da, h.db⟩

variable (P) in
/-- A vector of dual jets in the `(+, −, z)` components represents a vector of families. -/
structure SV (A : ℕ) (v : DV ℂ) (V : Fin 3 → CQ) : Prop where
  p : SJ P A v.1 (V 0 + CIq * V 1)
  m : SJ P A v.2.1 (V 0 - CIq * V 1)
  z : SJ P A v.2.2 (V 2)

/-- Degrees agree and modes are shifted by `±1` in the `±` components. -/
def WF (v : DV ℂ) : Prop :=
  v.1.D = v.2.2.D ∧ v.2.1.D = v.2.2.D ∧ v.1.μ = v.2.2.μ + 1 ∧ v.2.1.μ = v.2.2.μ - 1

variable (P) in
def FullV (v : DV ℂ) : Prop := Full P v.1 ∧ Full P v.2.1 ∧ Full P v.2.2

theorem SV.mono {A B : ℕ} {v : DV ℂ} {V : Fin 3 → CQ} (h : SV P A v V) (hB : B ≤ A) :
    SV P B v V := ⟨h.p.mono hB, h.m.mono hB, h.z.mono hB⟩

theorem sv_grad (hf : SJ P A f F) (hok : Ok P f) (hA : A ≤ P.T) (h1 : 1 ≤ A) :
    SV P (A - 1) (grad oC P f) (fun i => pderiv i F) :=
  ⟨sj_gP hf hA, sj_gM hf hok hA h1, sj_gz hf hok hA h1⟩

theorem normSq_CQ : normSq (Fin 3) ℂ[X] = map Polynomial.C (normSq (Fin 3) ℂ) := by
  simp [normSq_def]

theorem J_normSq : J (normSq (Fin 3) ℂ) = 1 + Polynomial.X := by
  apply Polynomial.funext; intro t
  simp [normSq_def, Fin.sum_univ_three, jv]
  linear_combination (t - 1) ^ 2 / 4 * Complex.I_sq

theorem sj_sq : SJ P A (sq oC) (normSq (Fin 3) ℂ[X]) := by
  constructor
  · rw [normSq_CQ, fst_map, J_normSq]
    refine LR_const _ _ fun n => ?_
    rcases n with _ | _ | n <;> simp [sq, cf_eq, oC_int, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [normSq_CQ, snd_map]
    exact LR_const _ _ fun n => by simp [sq, cf_eq]
  · rw [normSq_CQ, fst_map]; exact DM_normSq.congr (by simp [sq, oC_int]) (by simp [sq, oC_int])
  · rw [normSq_CQ, snd_map]; exact DM.zero

theorem J_wp : J (X 0 + C Complex.I * X 1) = 1 := by
  apply Polynomial.funext; intro t
  simp [jv]; linear_combination (t - 1) / 2 * Complex.I_sq

theorem J_wm : J (X 0 - C Complex.I * X 1) = Polynomial.X := by
  apply Polynomial.funext; intro t
  simp [jv]; linear_combination (1 - t) / 2 * Complex.I_sq

theorem fst_wp : fst (X 0 + CIq * X 1) = X 0 + C Complex.I * X 1 := by simp [fst_CC, fst_X]
theorem fst_wm : fst (X 0 - CIq * X 1) = X 0 - C Complex.I * X 1 := by simp [fst_CC, fst_X]
theorem snd_wp : snd (X 0 + CIq * X 1) = 0 := by simp [snd_add, snd_CC, snd_X]
theorem snd_wm : snd (X 0 - CIq * X 1) = 0 := by
  rw [sub_eq_add_neg, ← neg_mul CIq _, ← map_neg, ← Polynomial.C_neg, snd_add, snd_CC, snd_X, snd_X]
  simp

theorem sv_xv : SV P A (xv oC) (fun i => X i) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [fst_wp, J_wp]
    exact LR_const _ _ fun n => by
      rcases n with _ | n <;> simp [xv, cf_eq, oC_int, Polynomial.coeff_one]
  · rw [snd_wp]; exact LR_const _ _ fun n => by simp [xv, cf_eq]
  · rw [fst_wp]; exact DM_wp.congr (by simp [xv, oC_int]) (by simp [xv, oC_int])
  · rw [snd_wp]; exact DM.zero
  · rw [fst_wm, J_wm]
    exact LR_const _ _ fun n => by
      rcases n with _ | _ | n <;> simp [xv, cf_eq, oC_int, Polynomial.coeff_X]
  · rw [snd_wm]; exact LR_const _ _ fun n => by simp [xv, cf_eq]
  · rw [fst_wm]; exact DM_wm.congr (by simp [xv, oC_int]) (by simp [xv, oC_int])
  · rw [snd_wm]; exact DM.zero
  · simp only [fst_X]
    exact LR_const _ _ fun n => by
      rcases n with _ | n <;> simp [xv, cf_eq, oC_int, Polynomial.coeff_one, jv]
  · rw [snd_X]; exact LR_const _ _ fun n => by simp [xv, cf_eq]
  · rw [fst_X]; exact DM_z.congr (by simp [xv, oC_int]) (by simp [xv, oC_int])
  · rw [snd_X]; exact DM.zero

theorem hgradR_apply (e : ℕ) (F : CQ) (i : Fin 3) :
    hgradR e F i = normSq (Fin 3) ℂ[X] * pderiv i F - C (Polynomial.C (e : ℂ)) * F * X i := by
  simp [hgradR, gradR]

theorem CC_int (c : ℤ) : (C (Polynomial.C (c : ℂ)) : CQ) = c := by simp

theorem CC_two : (C (Polynomial.C 2) : CQ) = 2 := by simp [map_ofNat]

theorem sv_hgrad {c : ℂ} (e : ℕ) (hc : c = e) (hf : SJ P A f F) (hok : Ok P f) (hA : A ≤ P.T)
    (h1 : 1 ≤ A) :
    SV P (A - 1) (hgrad oC P c f) (hgradR e F) ∧ FullV P (hgrad oC P c f) ∧
      WF (hgrad oC P c f) := by
  have g := sv_grad hf hok hA h1
  have x := sv_xv (P := P) (A := A - 1)
  have hf' := hf.mono (Nat.sub_le A 1)
  have hA' : A - 1 ≤ P.T := by omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine (sj_add (sj_mul sj_sq g.p hA') (sj_scal _ (sj_mul (sj_scal c hf') x.p hA')) full_mul
      (full_scal _ full_mul) hA' ?_ ?_).congr ?_
    · simp [mul, scal, sq, xv, grad, dwb, oC_add, oC_sub, oC_int]; ring
    · simp [mul, scal, sq, xv, grad, dwb, oC_add, oC_sub, oC_int]
    · rw [hgradR_apply, hgradR_apply, hc, oC_int, CC_int]; ring
  · refine (sj_add (sj_mul sj_sq g.m hA') (sj_scal _ (sj_mul (sj_scal c hf') x.m hA')) full_mul
      (full_scal _ full_mul) hA' ?_ ?_).congr ?_
    · simp [mul, scal, sq, xv, grad, dw, oC_add, oC_sub, oC_int]; ring
    · simp [mul, scal, sq, xv, grad, dw, oC_add, oC_sub, oC_int]; ring
    · rw [hgradR_apply, hgradR_apply, hc, oC_int, CC_int]; ring
  · refine (sj_add (sj_mul sj_sq g.z hA') (sj_scal _ (sj_mul (sj_scal c hf') x.z hA')) full_mul
      (full_scal _ full_mul) hA' ?_ ?_).congr ?_
    · simp [mul, scal, sq, xv, grad, dz, oC_add, oC_sub, oC_int]; ring
    · simp [mul, scal, sq, xv, grad, dz, oC_add, oC_sub, oC_int]
    · rw [hgradR_apply, hc, oC_int, CC_int]; ring
  · exact full_add full_mul (full_scal _ full_mul)
  · exact full_add full_mul (full_scal _ full_mul)
  · exact full_add full_mul (full_scal _ full_mul)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hgrad, add, mul, grad, scal, dwb, dw, dz, sq, oC_add, oC_sub, oC_int]

theorem sj_dot2 {v w : DV ℂ} {V W : Fin 3 → CQ} (hv : SV P A v V) (hw : SV P A w W) (wv : WF v)
    (ww : WF w) (hA : A ≤ P.T) :
    SJ P A (dot2 oC P v w) (C (Polynomial.C 2) * (V ⬝ᵥ W)) ∧ Full P (dot2 oC P v w) := by
  obtain ⟨v1, v2, v3, v4⟩ := wv
  obtain ⟨w1, w2, w3, w4⟩ := ww
  refine ⟨(sj_add (sj_add (sj_mul hv.p hw.m hA) (sj_mul hv.m hw.p hA) full_mul full_mul hA ?_ ?_)
    (sj_scal _ (sj_mul hv.z hw.z hA)) (full_add full_mul full_mul) (full_scal _ full_mul) hA ?_
    ?_).congr ?_, full_add (full_add full_mul full_mul) (full_scal _ full_mul)⟩
  · simp only [mul, oC_add, v1, v2, w1, w2]
  · simp only [mul, oC_add, v3, v4, w3, w4]; ring
  · simp only [mul, scal, add, oC_add, v1, v2, w1, w2]
  · simp only [mul, scal, add, oC_add, v3, v4, w3, w4]; ring
  · simp only [dotProduct, Fin.sum_univ_three, oC_int, CC_int, CC_two]
    linear_combination (-2 * V 1 * W 1) * CIq_sq

theorem sj_det3 {a b c : DV ℂ} {U V W : Fin 3 → CQ} (ha : SV P A a U) (hb : SV P A b V)
    (hc : SV P A c W) (wa : WF a) (wb : WF b) (wc : WF c) (hA : A ≤ P.T) :
    SJ P A (det3 oC P a b c) (C (Polynomial.C (-2 * Complex.I)) * (U ⬝ᵥ V ⨯₃ W)) := by
  obtain ⟨a1, a2, a3, a4⟩ := wa
  obtain ⟨b1, b2, b3, b4⟩ := wb
  obtain ⟨c1, c2, c3, c4⟩ := wc
  have h1 := sj_add (sj_mul hb.m hc.z hA) (sj_scal (oC.int (-1)) (sj_mul hb.z hc.m hA)) full_mul
    (full_scal _ full_mul) hA (by simp only [mul, scal, oC_add, b2, c2])
    (by simp only [mul, scal, oC_add, b4, c4]; ring)
  have h2 := sj_add (sj_mul hb.p hc.z hA) (sj_scal (oC.int (-1)) (sj_mul hb.z hc.p hA)) full_mul
    (full_scal _ full_mul) hA (by simp only [mul, scal, oC_add, b1, c1])
    (by simp only [mul, scal, oC_add, b3, c3]; ring)
  have h3 := sj_add (sj_mul hb.p hc.m hA) (sj_scal (oC.int (-1)) (sj_mul hb.m hc.p hA)) full_mul
    (full_scal _ full_mul) hA (by simp only [mul, scal, oC_add, b1, b2, c1, c2])
    (by simp only [mul, scal, oC_add, b3, b4, c3, c4]; ring)
  have h12 := sj_add (sj_mul ha.p h1 hA) (sj_scal (oC.int (-1)) (sj_mul ha.m h2 hA)) full_mul
    (full_scal _ full_mul) hA
    (by simp only [mul, scal, add, oC_add, a1, a2, b1, b2, c1, c2])
    (by simp only [mul, scal, add, oC_add, a3, a4, b3, b4, c3, c4]; ring)
  refine (sj_add h12 (sj_mul ha.z h3 hA) (full_add full_mul (full_scal _ full_mul)) full_mul hA
    (by simp only [mul, scal, add, oC_add, a1, a2, b1, b2, c1, c2])
    (by simp only [mul, scal, add, oC_add, a3, a4, b3, b4, c3, c4]; ring)).congr ?_
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, oC_int, CC_int, map_mul, map_neg,
    CC_two]
  simp
  ring

end Sem

/-! ## Assembly: the pipeline computes the pole jets of the symbolic rank numerator -/

section Assembly

/-- The parameters `(6, L, j, k)` over `ℂ`. -/
abbrev Pc (L j k : ℕ) : Par ℂ := ⟨6, (L : ℂ), (j : ℂ), (k : ℂ)⟩

theorem hgradR_C_mul (e : ℕ) (c : ℂ[X]) (F : CQ) (i : Fin 3) :
    hgradR e (C c * F) i = C c * hgradR e F i := by
  rw [hgradR_apply, hgradR_apply, pderiv_C_mul]; ring

theorem fst_hgradR (e : ℕ) (F : CQ) (i : Fin 3) : fst (hgradR e F i) = hgradR e (fst F) i := by
  change MvPolynomial.map (Polynomial.evalRingHom 0) (hgradR e F i) =
    hgradR e (MvPolynomial.map (Polynomial.evalRingHom 0) F) i
  exact congrFun (NullCone.map_hgradR (Polynomial.evalRingHom 0) e F) i

theorem hgradR_map (e : ℕ) (f : CP) (i : Fin 3) :
    hgradR e (MvPolynomial.map Polynomial.C f) i = MvPolynomial.map Polynomial.C (hgradR e f i) :=
  (congrFun (NullCone.map_hgradR Polynomial.C e f) i).symm

theorem fst_CX_mul (f : CP) : fst (C Polynomial.X * MvPolynomial.map Polynomial.C f) = 0 := by
  rw [map_mul, fst_C, fst_map]; simp

theorem snd_CX_mul (f : CP) : snd (C Polynomial.X * MvPolynomial.map Polynomial.C f) = f := by
  rw [snd_C_mul, snd_map, fst_map]; simp

theorem dot_mul (V W : Fin 3 → CQ) (c : CQ) : (V ⬝ᵥ fun i => c * W i) = c * (V ⬝ᵥ W) := by
  simp only [dotProduct, Fin.sum_univ_three]; ring

/-- The three gradients of the rank numerator, with the pipeline's factors `2`. -/
theorem det_chain (e : ℕ) (V : Fin 3 → CQ) :
    C (Polynomial.C (-2 * Complex.I)) *
      (hgradR (2 * e) (C (Polynomial.C 2) * (V ⬝ᵥ V)) ⬝ᵥ
        hgradR (3 * e + 2) (C (Polynomial.C 2) * (V ⬝ᵥ hgradR (2 * e) (C (Polynomial.C 2) *
          (V ⬝ᵥ V)))) ⨯₃
        hgradR (4 * e + 4) (C (Polynomial.C 2) * (V ⬝ᵥ hgradR (3 * e + 2) (C (Polynomial.C 2) *
          (V ⬝ᵥ hgradR (2 * e) (C (Polynomial.C 2) * (V ⬝ᵥ V))))))) =
      C (Polynomial.C (-128 * Complex.I)) * detV e V := by
  have h1 : hgradR (2 * e) (C (Polynomial.C 2) * (V ⬝ᵥ V)) =
      fun i => C (Polynomial.C 2) * hgradR (2 * e) (qV V) i := funext fun i => hgradR_C_mul ..
  have h2 : hgradR (3 * e + 2) (C (Polynomial.C 2) * (V ⬝ᵥ hgradR (2 * e) (C (Polynomial.C 2) *
      (V ⬝ᵥ V)))) = fun i => C (Polynomial.C 2) * C (Polynomial.C 2) *
        hgradR (3 * e + 2) (NullCone.pV e V) i := by
    rw [h1, dot_mul]; funext i; rw [hgradR_C_mul, hgradR_C_mul, NullCone.pV]; ring
  have h3 : hgradR (4 * e + 4) (C (Polynomial.C 2) * (V ⬝ᵥ hgradR (3 * e + 2)
      (C (Polynomial.C 2) * (V ⬝ᵥ hgradR (2 * e) (C (Polynomial.C 2) * (V ⬝ᵥ V)))))) =
      fun i => C (Polynomial.C 2) * (C (Polynomial.C 2) * C (Polynomial.C 2)) *
        hgradR (4 * e + 4) (NullCone.wV e V) i := by
    rw [h2]; funext i
    simp only [mul_assoc, dot_mul, hgradR_C_mul]
    rw [NullCone.wV]
  rw [h3, h2, h1, detV]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have : (C (Polynomial.C (-128 * Complex.I)) : CQ) =
      C (Polynomial.C (-2 * Complex.I)) * (C (Polynomial.C 2)) ^ 6 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]; congr 2; ring
  rw [this]; ring

variable {P : Par ℂ} {A : ℕ}

/-- Base part from one jet, `τ`-part from another. -/
theorem sj_combine {a b : DJ ℂ} {G H : CQ} (ha : SJ P A a G) (hb : SJ P A b H) (hG : snd G = 0)
    (hH : fst H = 0) (hD : a.D = b.D) (hμ : a.μ = b.μ) :
    SJ P A ⟨b.D, b.μ, a.a, b.b⟩ (G + H) := by
  constructor
  · rw [map_add, hH, add_zero]; exact ha.la
  · rw [snd_add, hG, zero_add]; exact hb.lb
  · rw [map_add, hH, add_zero]; exact ha.da.congr hD hμ
  · rw [snd_add, hG, zero_add]; exact hb.db

/-- The family `S^j V₀ + τ V₁` computed by the pipeline: `V₀ = hgrad(2L+1) H₀`,
`V₁ = hgrad(2(L+j)+1) h`, with `S^j` scaled to `Sa`. -/
def Vs (L j : ℕ) (H0a ha Sa : CP) : Fin 3 → CQ := fun i =>
  MvPolynomial.map Polynomial.C Sa * hgradR (2 * L + 1) (MvPolynomial.map Polynomial.C H0a) i +
    hgradR (2 * (L + j) + 1) (C Polynomial.X * MvPolynomial.map Polynomial.C ha) i

/-- The initial data: polynomials whose pole jets are the pipeline's initial lists. -/
structure Init (L j k : ℕ) (H0a ha Sa : CP) : Prop where
  hH : LR 6 (harmCoeffs oC (Pc L j k) (L : ℂ) (oC.int 0)) (J H0a)
  dH : DM L 0 H0a
  hh : LR 6 (harmCoeffs oC (Pc L j k) (oC.add (L : ℂ) (j : ℂ)) (k : ℂ)) (J ha)
  dh : DM (L + j) k ha
  hS : LR 6 (sPowCoeffs oC (Pc L j k)) (J Sa)
  dS : DM (2 * j) 0 Sa

theorem hgradR_zero (e : ℕ) (i : Fin 3) : hgradR e (0 : CP) i = 0 := by
  simp [hgradR, gradR]

theorem sv_vField {L j k : ℕ} {H0a ha Sa : CP} (h : Init L j k H0a ha Sa) :
    SV (Pc L j k) 5 (vField oC (Pc L j k)) (Vs L j H0a ha Sa) ∧ WF (vField oC (Pc L j k)) := by
  have sH : SJ (Pc L j k) 6 ⟨(L : ℂ), oC.int 0, harmCoeffs oC (Pc L j k) (L : ℂ) (oC.int 0), []⟩
      (MvPolynomial.map Polynomial.C H0a) :=
    ⟨by rw [fst_map]; exact h.hH, by rw [snd_map]; exact LR_const _ _ fun n => by simp [cf_eq],
      by rw [fst_map]; exact h.dH.congr rfl (by simp [oC_int]),
      by rw [snd_map]; exact DM.zero⟩
  have oH : Ok (Pc L j k) ⟨(L : ℂ), oC.int 0, harmCoeffs oC (Pc L j k) (L : ℂ) (oC.int 0), []⟩ :=
    ⟨Or.inl (by simp [harmCoeffs]), Or.inr rfl⟩
  have sF : SJ (Pc L j k) 6 ⟨oC.add (oC.add (L : ℂ) (j : ℂ)) (j : ℂ), oC.int 0, [],
      harmCoeffs oC (Pc L j k) (oC.add (L : ℂ) (j : ℂ)) (k : ℂ)⟩
      (C Polynomial.X * MvPolynomial.map Polynomial.C ha) :=
    ⟨by rw [fst_CX_mul]; exact LR_const _ _ fun n => by simp [cf_eq],
      by rw [snd_CX_mul]; exact h.hh, by rw [fst_CX_mul]; exact DM.zero,
      by rw [snd_CX_mul]; exact h.dh.congr (by simp [oC_add]) (by simp [oC_int])⟩
  have oF : Ok (Pc L j k) ⟨oC.add (oC.add (L : ℂ) (j : ℂ)) (j : ℂ), oC.int 0, [],
      harmCoeffs oC (Pc L j k) (oC.add (L : ℂ) (j : ℂ)) (k : ℂ)⟩ :=
    ⟨Or.inr rfl, Or.inl (by simp [harmCoeffs])⟩
  have sS : SJ (Pc L j k) 6 ⟨oC.mul (oC.int 2) (j : ℂ), oC.int 0, sPowCoeffs oC (Pc L j k), []⟩
      (MvPolynomial.map Polynomial.C Sa) :=
    ⟨by rw [fst_map]; exact h.hS, by rw [snd_map]; exact LR_const _ _ fun n => by simp [cf_eq],
      by rw [fst_map]; exact h.dS.congr (by simp [oC_mul, oC_int]) (by simp [oC_int]),
      by rw [snd_map]; exact DM.zero⟩
  have v0 := sv_hgrad (P := Pc L j k) (2 * L + 1) (c := oC.add (oC.mul (oC.int 2) (L : ℂ))
    (oC.int 1)) (by simp [oC_add, oC_mul, oC_int]) sH oH le_rfl (by norm_num)
  have v1 := sv_hgrad (P := Pc L j k) (2 * (L + j) + 1)
    (c := oC.add (oC.mul (oC.int 2) (oC.add (L : ℂ) (j : ℂ))) (oC.int 1))
    (by simp [oC_add, oC_mul, oC_int]) sF oF le_rfl (by norm_num)
  have sS5 := sS.mono (show 5 ≤ 6 by norm_num)
  have h5 : (5 : ℕ) ≤ (Pc L j k).T := by norm_num
  have hG (a b : CP) : snd (MvPolynomial.map Polynomial.C Sa * (MvPolynomial.map Polynomial.C a +
      CIq * MvPolynomial.map Polynomial.C b)) = 0 := by
    rw [snd_mul, snd_map, snd_add, snd_CC]; simp [snd_map]
  have hG' (a b : CP) : snd (MvPolynomial.map Polynomial.C Sa * (MvPolynomial.map Polynomial.C a -
      CIq * MvPolynomial.map Polynomial.C b)) = 0 := by
    rw [sub_eq_add_neg, ← neg_mul CIq _, ← map_neg, ← Polynomial.C_neg, snd_mul,
      snd_map, snd_add, snd_CC]
    simp [snd_map]
  have hF (i : Fin 3) : fst (hgradR (2 * (L + j) + 1)
      (C Polynomial.X * MvPolynomial.map Polynomial.C ha) i) = 0 := by
    rw [fst_hgradR, fst_CX_mul, hgradR_zero]
  refine ⟨⟨?_, ?_, ?_⟩, v1.2.2⟩
  · refine (sj_combine (sj_mul sS5 v0.1.p h5) v1.1.p ?_ ?_ ?_ ?_).congr ?_
    · rw [hgradR_map, hgradR_map]; exact hG _ _
    · rw [map_add, map_mul, hF, hF]; simp
    · simp [mul, hgrad, add, grad, sq, scal, dwb, oC_add, oC_mul, oC_sub, oC_int]; ring
    · simp [mul, hgrad, add, grad, sq, scal, dwb, oC_add, oC_mul, oC_sub, oC_int]
    · simp only [Vs]; ring
  · refine (sj_combine (sj_mul sS5 v0.1.m h5) v1.1.m ?_ ?_ ?_ ?_).congr ?_
    · rw [hgradR_map, hgradR_map]; exact hG' _ _
    · rw [map_sub, map_mul, hF, hF]; simp
    · simp [mul, hgrad, add, grad, sq, scal, dw, oC_add, oC_mul, oC_sub, oC_int]; ring
    · simp [mul, hgrad, add, grad, sq, scal, dw, oC_add, oC_mul, oC_sub, oC_int]
    · simp only [Vs]; ring
  · refine (sj_combine (sj_mul sS5 v0.1.z h5) v1.1.z ?_ ?_ ?_ ?_).congr ?_
    · rw [hgradR_map, snd_mul, snd_map, snd_map]; simp
    · exact hF 2
    · simp [mul, hgrad, add, grad, sq, scal, dz, oC_add, oC_mul, oC_sub, oC_int]; ring
    · simp [mul, hgrad, add, grad, sq, scal, dz, oC_add, oC_mul, oC_sub, oC_int]
    · simp only [Vs]

/-- **The pipeline computes the pole jets of the rank numerator.** -/
theorem sj_detJet {L j k : ℕ} {H0a ha Sa : CP} (h : Init L j k H0a ha Sa) :
    SJ (Pc L j k) 2 (detJet oC (Pc L j k))
      (C (Polynomial.C (-128 * Complex.I)) * detV (2 * (L + j) + 3) (Vs L j H0a ha Sa)) := by
  obtain ⟨hv, wv⟩ := sv_vField h
  have d1 := sj_dot2 hv hv wv wv (by norm_num)
  have g1 := sv_hgrad (2 * (2 * (L + j) + 3))
    (c := oC.mul (oC.int 2) (oC.add (oC.mul (oC.int 2) (oC.add (L : ℂ) (j : ℂ))) (oC.int 3)))
    (by simp [oC_add, oC_mul, oC_int]) d1.1 d1.2.ok (by norm_num) (by norm_num)
  have d2 := sj_dot2 (hv.mono (by norm_num : 4 ≤ 5)) g1.1 wv g1.2.2 (by norm_num)
  have g2 := sv_hgrad (3 * (2 * (L + j) + 3) + 2)
    (c := oC.add (oC.mul (oC.int 3) (oC.add (oC.mul (oC.int 2) (oC.add (L : ℂ) (j : ℂ)))
      (oC.int 3))) (oC.int 2))
    (by simp [oC_add, oC_mul, oC_int]) d2.1 d2.2.ok (by norm_num) (by norm_num)
  have d3 := sj_dot2 (hv.mono (by norm_num : 3 ≤ 5)) g2.1 wv g2.2.2 (by norm_num)
  have g3 := sv_hgrad (4 * (2 * (L + j) + 3) + 4)
    (c := oC.add (oC.mul (oC.int 4) (oC.add (oC.mul (oC.int 2) (oC.add (L : ℂ) (j : ℂ)))
      (oC.int 3))) (oC.int 4))
    (by simp [oC_add, oC_mul, oC_int]) d3.1 d3.2.ok (by norm_num) (by norm_num)
  have dt := sj_det3 (g1.1.mono (by norm_num : 2 ≤ 4)) (g2.1.mono (by norm_num : 2 ≤ 3)) g3.1
    g1.2.2 g2.2.2 g3.2.2 (by norm_num)
  exact dt.congr (det_chain _ _)

/-- The pole coefficients are `−128 i` times the first two pole-jet coefficients of the
`τ`-part of the rank numerator. -/
theorem pole_link {L j k : ℕ} {H0a ha Sa : CP} (h : Init L j k H0a ha Sa) :
    (pole oC (Pc L j k)).1 = -128 * Complex.I *
        (J (snd (detV (2 * (L + j) + 3) (Vs L j H0a ha Sa)))).coeff 0 ∧
      (pole oC (Pc L j k)).2 = -128 * Complex.I *
        (J (snd (detV (2 * (L + j) + 3) (Vs L j H0a ha Sa)))).coeff 1 := by
  have hb := (sj_detJet h).lb
  rw [snd_CC, J_C] at hb
  exact ⟨by rw [pole, hb 0 (by norm_num), Polynomial.coeff_C_mul],
    by rw [pole, hb 1 (by norm_num), Polynomial.coeff_C_mul]⟩

end Assembly

/-! ## Harmonic pole jets -/

section Harm

theorem DM.of_hom {n : ℕ} {μ : ℂ} {h : CP} (hh : h.IsHomogeneous n)
    (hr : rotOp h = C (Complex.I * μ) * h) : DM n μ h :=
  ⟨by rw [eulerOp, hh.sum_X_mul_pderiv, nsmul_eq_mul, map_natCast], hr⟩

theorem two_CP_ne : (2 : CP) ≠ 0 := by
  rw [← map_ofNat C 2]; exact (C_ne_zero).2 two_ne_zero

/-- A homogeneous polynomial with a mode is determined by its pole jet. -/
theorem eq_zero_of_J (n : ℕ) : ∀ (h : CP) (μ : ℂ), h.IsHomogeneous n →
    rotOp h = C (Complex.I * μ) * h → J h = 0 → h = 0 := by
  induction n with
  | zero =>
    intro h μ hh _ hJ
    by_contra hne
    have h0 := (totalDegree_eq_zero_iff_eq_C).1 (hh.totalDegree hne)
    rw [h0] at hJ hne
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
      mul_one, Polynomial.C_eq_zero] at hJ
    exact hne (by rw [hJ, C_0])
  | succ n ih =>
    intro h μ hh hr hJ
    have dm := DM.of_hom hh hr
    have hd : ∀ i, (pderiv i h).IsHomogeneous n := fun i => by simpa using hh.pderiv (i := i)
    have hP : dP h = 0 := ih _ (μ + 1) ((hd 0).add ((hd 1).C_mul _)) dm.dP.rot
      (by rw [J_dP, hJ]; simp)
    have hM : dM h = 0 := ih _ (μ - 1) ((hd 0).sub ((hd 1).C_mul _)) dm.dM.rot
      (by rw [J_dM dm, hJ]; simp)
    have hZ : pderiv 2 h = 0 := ih _ μ (hd 2) dm.dz.rot (by rw [J_dz dm, hJ]; simp)
    have h0 : pderiv 0 h = 0 := by
      have : (2 : CP) * pderiv 0 h = dP h + dM h := by simp only [dP, dM]; ring
      rw [hP, hM, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left two_CP_ne
    have h1 : pderiv 1 h = 0 := by
      have : C Complex.I * pderiv 1 h = 0 := by rw [← hP, dP, h0, zero_add]
      exact (mul_eq_zero.1 this).resolve_left ((C_ne_zero).2 Complex.I_ne_zero)
    have he := hh.sum_X_mul_pderiv
    simp only [Fin.sum_univ_three, h0, h1, hZ, mul_zero, add_zero] at he
    exact (smul_eq_zero.1 he.symm).resolve_left (Nat.succ_ne_zero n)

theorem laplacian_eq_dP_dM (h : CP) :
    MvPolynomial.laplacian h = dP (dM h) + pderiv 2 (pderiv 2 h) := by
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three]
  simp only [dP, dM, map_sub, pderiv_C_mul, pderiv_comm (1 : Fin 3) 0 h]
  linear_combination (pderiv 1 (pderiv 1 h)) * CI_sq

/-- The Laplacian in the pole chart. -/
theorem J_lap {D μ : ℂ} {h : CP} (dm : DM D μ h) :
    J (MvPolynomial.laplacian h) =
      4 * (Polynomial.C (μ + 1) * d (J h) + Polynomial.X * d (d (J h))) +
      Polynomial.C ((D - μ) * (D - μ - 1)) * J h -
      Polynomial.C (2 * (2 * D - 2 * μ - 3)) * (Polynomial.X * d (J h)) +
      4 * (Polynomial.X * d (Polynomial.X * d (J h)) - Polynomial.X * d (J h)) := by
  have e : J (dP (dM h) + pderiv 2 (pderiv 2 h)) = J (dP (dM h)) + J (pderiv 2 (pderiv 2 h)) :=
    map_add _ _ _
  rw [laplacian_eq_dP_dM, e, J_dP, J_dM dm, J_dz dm.dz, J_dz dm]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_ofNat, map_mul, map_sub, map_add, map_one, map_ofNat]
  ring

/-- **The harmonic recursion** of the pole-jet coefficients. -/
theorem harm_rec {D μ : ℂ} {h : CP} (dm : DM D μ h) (hl : MvPolynomial.laplacian h = 0)
    (m : ℕ) : 4 * ((m : ℂ) + 1) * (μ + m + 1) * (J h).coeff (m + 1) =
      -((D - μ - 2 * m) * (D - μ - 2 * m - 1)) * (J h).coeff m := by
  have e := congrArg (fun p : ℂ[X] => p.coeff m) (J_lap dm)
  simp only [hl, map_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, coeff_X_derivative,
    Polynomial.coeff_derivative] at e
  linear_combination -e

theorem prod_eq (l : List ℂ) : oC.prod l = l.prod := by
  induction l with
  | nil => simp [Ops.prod, ringOps]
  | cons a l ih => simp only [Ops.prod, List.foldr_cons, List.prod_cons] at ih ⊢; rw [ih]; rfl

theorem harm_cf_succ (L j k : ℕ) (D μ : ℂ) (m : ℕ) (hm : m + 1 < 6) :
    4 * ((m : ℂ) + 1) * (μ + m + 1) * oC.cf (harmCoeffs oC (Pc L j k) D μ) (m + 1) =
      -((D - μ - 2 * m) * (D - μ - 2 * m - 1)) * oC.cf (harmCoeffs oC (Pc L j k) D μ) m := by
  have hm' : m + 1 < (Pc L j k).T := hm
  rw [cf_eq, cf_eq, harmCoeffs, getD_map_range _ _ _ hm', getD_map_range _ _ _ (by omega)]
  have hm5 : m < 5 := by omega
  interval_cases m <;>
    simp [prod_eq, List.range_succ, oC_mul, oC_int, oC_sub, oC_add] <;> ring

theorem harm_cf_zero (L j k μ : ℕ) (D : ℂ) :
    oC.cf (harmCoeffs oC (Pc L j k) D (μ : ℂ)) 0 =
      ((∏ i ∈ Finset.range 6, 4 * (i + 1) * (μ + i + 1) : ℕ) : ℂ) := by
  rw [cf_eq, harmCoeffs, getD_map_range _ _ _ (by norm_num)]
  simp [prod_eq, List.range_succ, oC_mul, oC_int, oC_sub, oC_add, Finset.prod_range_succ]
  ring

theorem harm_cf_zero_ne (L j k μ : ℕ) (D : ℂ) :
    oC.cf (harmCoeffs oC (Pc L j k) D (μ : ℂ)) 0 ≠ 0 := by
  rw [harm_cf_zero, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
  intro i _; positivity

/-- **Normalization.** A nonzero harmonic homogeneous polynomial of mode `μ ≥ 0`, suitably
scaled, has the pipeline's harmonic coefficients as its pole jet. -/
theorem exists_normalize (L j k : ℕ) {n μ : ℕ} {D μc : ℂ} (hD : D = n) (hμ : μc = μ) {h : CP}
    (hh : h.IsHomogeneous n) (hr : rotOp h = C (Complex.I * μ) * h)
    (hl : MvPolynomial.laplacian h = 0) (hne : h ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ LR 6 (harmCoeffs oC (Pc L j k) D μc) (J (C c * h)) := by
  subst hD hμ
  have dm := DM.of_hom hh hr
  have hK (m : ℕ) : 4 * ((m : ℂ) + 1) * ((μ : ℂ) + m + 1) ≠ 0 := by
    have : 4 * ((m : ℂ) + 1) * ((μ : ℂ) + m + 1) = ((4 * (m + 1) * (μ + m + 1) : ℕ) : ℂ) := by
      push_cast; ring
    rw [this, Nat.cast_ne_zero]; positivity
  have ha : (J h).coeff 0 ≠ 0 := by
    intro h0
    have hall : ∀ m, (J h).coeff m = 0 := by
      intro m
      induction m with
      | zero => exact h0
      | succ m ih =>
        have := harm_rec dm hl m
        rw [ih, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left (hK m)
    exact hne (eq_zero_of_J n h μ hh hr (by ext m; simp [hall m]))
  refine ⟨oC.cf (harmCoeffs oC (Pc L j k) (n : ℂ) (μ : ℂ)) 0 / (J h).coeff 0,
    div_ne_zero (harm_cf_zero_ne L j k μ _) ha, ?_⟩
  intro m hm
  rw [J_C, Polynomial.coeff_C_mul]
  induction m with
  | zero => field_simp
  | succ m ih =>
    have e1 := harm_rec dm hl m
    have e2 := harm_cf_succ L j k (n : ℂ) (μ : ℂ) m hm
    have ih' := ih (by omega)
    apply mul_left_cancel₀ (hK m)
    rw [e2, ih']
    linear_combination (-(oC.cf (harmCoeffs oC (Pc L j k) (n : ℂ) (μ : ℂ)) 0 / (J h).coeff 0)) * e1

theorem list_prod_range (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

theorem prod_range_sub (j n : ℕ) :
    ∏ t ∈ Finset.range n, ((j : ℂ) - t) = (n.factorial : ℂ) * (j.choose n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hc := Nat.choose_succ_right_eq j n
    rcases le_or_gt n j with hnj | hnj
    · have : ((j.choose (n + 1) * (n + 1) : ℕ) : ℂ) = ((j.choose n * (j - n) : ℕ) : ℂ) := by
        rw [hc]
      push_cast [hnj] at this
      push_cast
      linear_combination (-(n.factorial : ℂ)) * this
    · rw [Nat.choose_eq_zero_of_lt hnj, Nat.choose_eq_zero_of_lt (by omega)]
      simp

theorem prod_sub_choose (j n : ℕ) :
    oC.prod ((List.range n).map fun t => oC.sub (j : ℂ) (oC.int t)) =
      (n.factorial : ℂ) * (j.choose n : ℂ) := by
  simp only [bind_pure_comp, List.map_eq_map, List.map_map, prod_eq, list_prod_range]
  simpa [oC_sub, oC_int] using prod_range_sub j n

theorem J_sPow (j : ℕ) : J (C 720 * normSq (Fin 3) ℂ ^ j) =
    Polynomial.C 720 * (1 + Polynomial.X) ^ j := by
  rw [show J (C 720 * normSq (Fin 3) ℂ ^ j) = J (C 720) * J (normSq (Fin 3) ℂ) ^ j by
    simp only [map_mul, map_pow], J_normSq]
  simp

theorem LR_sPow (L j k : ℕ) :
    LR 6 (sPowCoeffs oC (Pc L j k)) (J (C 720 * normSq (Fin 3) ℂ ^ j)) := by
  intro n hn
  rw [J_sPow, Polynomial.coeff_C_mul, Polynomial.coeff_one_add_X_pow, cf_eq, sPowCoeffs,
    getD_map_range _ _ _ hn]
  rw [prod_sub_choose]
  interval_cases n <;> simp [List.range_succ, oC_mul, oC_int, Nat.factorial] <;> ring

theorem DM_sPow (j : ℕ) : DM (2 * j) 0 (C 720 * normSq (Fin 3) ℂ ^ j) :=
  ((DM_normSq.pow j).C_mul 720).congr (by ring) (by ring)

end Harm

/-! ## Scaling, and the statement of the link -/

section Scale

theorem hgradR_Cmul_gen {R : Type*} [CommRing R] (e : ℕ) (c : R) (F : MvPolynomial (Fin 3) R)
    (i : Fin 3) : hgradR e (C c * F) i = C c * hgradR e F i := by
  simp [hgradR, gradR]; ring

/-- The rank numerator is homogeneous of degree `9` in the field. -/
theorem detV_smul {R : Type*} [CommRing R] (e : ℕ) (c : R) (V : Fin 3 → MvPolynomial (Fin 3) R) :
    detV e (fun i => C c * V i) = C c ^ 9 * detV e V := by
  have hq : qV (fun i => C c * V i) = C (c ^ 2) * qV V := by
    simp only [qV, dotProduct, Fin.sum_univ_three, map_pow]; ring
  have hgq : hgradR (2 * e) (qV fun i => C c * V i) =
      fun i => C (c ^ 2) * hgradR (2 * e) (qV V) i := by
    rw [hq]; funext i; rw [hgradR_Cmul_gen]
  have hp : NullCone.pV e (fun i => C c * V i) = C (c ^ 3) * NullCone.pV e V := by
    rw [NullCone.pV, hgq, NullCone.pV]
    simp only [dotProduct, Fin.sum_univ_three, map_pow]; ring
  have hgp : hgradR (3 * e + 2) (NullCone.pV e fun i => C c * V i) =
      fun i => C (c ^ 3) * hgradR (3 * e + 2) (NullCone.pV e V) i := by
    rw [hp]; funext i; rw [hgradR_Cmul_gen]
  have hw : NullCone.wV e (fun i => C c * V i) = C (c ^ 4) * NullCone.wV e V := by
    rw [NullCone.wV, hgp, NullCone.wV]
    simp only [dotProduct, Fin.sum_univ_three, map_pow]; ring
  have hgw : hgradR (4 * e + 4) (NullCone.wV e fun i => C c * V i) =
      fun i => C (c ^ 4) * hgradR (4 * e + 4) (NullCone.wV e V) i := by
    rw [hw]; funext i; rw [hgradR_Cmul_gen]
  rw [detV, hgq, hgp, hgw, detV]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_pow]
  ring

/-- The complex family `V₀ + τ V₁`. -/
def VsymC (V0 V1 : Fin 3 → CP) : Fin 3 → CQ := fun i =>
  MvPolynomial.map Polynomial.C (V0 i) + C Polynomial.X * MvPolynomial.map Polynomial.C (V1 i)

/-- `τ ↦ a τ`. -/
def sig (a : ℂ) : ℂ[X] →+* ℂ[X] := (Polynomial.aeval (Polynomial.C a * Polynomial.X)).toRingHom

theorem sig_C (a c : ℂ) : sig a (Polynomial.C c) = Polynomial.C c := by simp [sig]

theorem sig_X (a : ℂ) : sig a Polynomial.X = Polynomial.C a * Polynomial.X := by simp [sig]

theorem sig_coeff_one (a : ℂ) (p : ℂ[X]) : (sig a p).coeff 1 = a * p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, mul_add]
  | monomial n c =>
    simp only [sig, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs <;> subst_vars <;> simp_all [mul_comm]

theorem snd_map_sig (a : ℂ) (F : CQ) : snd (MvPolynomial.map (sig a) F) = C a * snd F := by
  ext m; simp [coeff_snd, MvPolynomial.coeff_map, sig_coeff_one, MvPolynomial.coeff_C_mul]

theorem map_sig_VsymC (a : ℂ) (V0 V1 : Fin 3 → CP) :
    (fun i => MvPolynomial.map (sig a) (VsymC V0 V1 i)) = VsymC V0 fun i => C a * V1 i := by
  have hc : (sig a).comp Polynomial.C = Polynomial.C := by ext c; simp [sig_C]
  funext i
  simp only [VsymC, map_add, map_mul, MvPolynomial.map_C, sig_X, MvPolynomial.map_map, hc]
  ring

theorem snd_CC_pow (c : ℂ) (n : ℕ) (F : CQ) :
    snd (C (Polynomial.C c) ^ n * F) = C (c ^ n) * snd F := by
  rw [← map_pow, ← map_pow, snd_CC]

/-- Rescaling the base field by `α ≠ 0` and the direction by `β` rescales the `τ`-part of the
rank numerator by `α⁸ β`. -/
theorem snd_detV_scale (e : ℕ) {α : ℂ} (β : ℂ) (hα : α ≠ 0) (W0 W1 : Fin 3 → CP) :
    snd (detV e (VsymC (fun i => C α * W0 i) fun i => C β * W1 i)) =
      C (α ^ 8 * β) * snd (detV e (VsymC W0 W1)) := by
  have h1 : VsymC (fun i => C α * W0 i) (fun i => C β * W1 i) =
      fun i => C (Polynomial.C α) * VsymC W0 (fun i => C (β / α) * W1 i) i := by
    funext i
    simp only [VsymC, map_mul, MvPolynomial.map_C]
    rw [show (C (Polynomial.C β) : CQ) = C (Polynomial.C α) * C (Polynomial.C (β / α)) by
      rw [← map_mul, ← map_mul]; congr 2; field_simp]
    ring
  rw [h1, detV_smul, ← map_sig_VsymC, ← NullCone.map_detV, snd_CC_pow, snd_map_sig, ← mul_assoc,
    ← map_mul]
  congr 2
  field_simp

theorem Vs_eq (L j : ℕ) (c0 c1 : ℂ) (H0 h : CP) :
    Vs L j (C c0 * H0) (C c1 * h) (C 720 * normSq (Fin 3) ℂ ^ j) =
      VsymC (fun i => C (720 * c0) * (normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) H0 i))
        (fun i => C c1 * hgradR (2 * (L + j) + 1) h i) := by
  funext i
  simp only [Vs, VsymC, hgradR_map, hgradR_Cmul_gen, map_mul, map_pow,
    MvPolynomial.map_C]
  ring

/-- **Link (B).** Let `H₀` be harmonic, homogeneous of degree `L` and axisymmetric, and `h`
harmonic, homogeneous of degree `L + j` and of mode `k`, both nonzero. If the `τ`-linear part of
the rank numerator of `S^j V₀ + τ V₁` vanishes, then both pole coefficients of the pipeline vanish
at `(L, j, k)`. -/
theorem pole_zero_of_snd {L j k : ℕ} {H0 h : CP} (hH : H0.IsHomogeneous L) (rH : rotOp H0 = 0)
    (lH : MvPolynomial.laplacian H0 = 0) (nH : H0 ≠ 0) (hh : h.IsHomogeneous (L + j))
    (rh : rotOp h = C (Complex.I * k) * h) (lh : MvPolynomial.laplacian h = 0) (nh : h ≠ 0)
    (h0 : snd (detV (2 * (L + j) + 3)
      (VsymC (fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) H0 i)
        (hgradR (2 * (L + j) + 1) h))) = 0) :
    (pole (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0 ∧ (pole (ringOps ℤ) ⟨6, L, j, k⟩).2 = 0 := by
  have rH' : rotOp H0 = C (Complex.I * ((0 : ℕ) : ℂ)) * H0 := by rw [rH]; simp
  obtain ⟨c0, hc0, hH'⟩ := exists_normalize L j k (n := L) (μ := 0) (D := (L : ℂ))
    (μc := oC.int 0) rfl (by simp [oC_int]) hH rH' lH nH
  obtain ⟨c1, hc1, hh'⟩ := exists_normalize L j k (n := L + j) (μ := k)
    (D := oC.add (L : ℂ) (j : ℂ)) (μc := (k : ℂ)) (by simp [oC_add]) rfl hh rh lh nh
  have init : Init L j k (C c0 * H0) (C c1 * h) (C 720 * normSq (Fin 3) ℂ ^ j) :=
    ⟨hH', ((DM.of_hom hH rH').C_mul c0).congr rfl (by simp), hh',
      ((DM.of_hom hh rh).C_mul c1).congr (by push_cast; ring) rfl, LR_sPow L j k, DM_sPow j⟩
  have hs : snd (detV (2 * (L + j) + 3)
      (Vs L j (C c0 * H0) (C c1 * h) (C 720 * normSq (Fin 3) ℂ ^ j))) = 0 := by
    rw [Vs_eq, snd_detV_scale _ _ (mul_ne_zero (by norm_num) hc0), h0, mul_zero]
  obtain ⟨p1, p2⟩ := pole_link init
  simp only [hs, map_zero] at p1 p2
  simp only [Polynomial.coeff_zero, mul_zero] at p1 p2
  have hr := pole_rel (resp_hom (Int.castRingHom ℂ))
    (show RP (fun a b => Int.castRingHom ℂ a = b) (⟨6, L, j, k⟩ : Par ℤ) (Pc L j k) from
      ⟨rfl, by simp, by simp, by simp⟩)
  exact ⟨by simpa using hr.1.trans p1, by simpa using hr.2.trans p2⟩

end Scale

end PlasmaLean.Fields.PoleJet
