/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BinaryForms
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# The axis of the leading multipole (note §12, "Counting the roots")

Part of Q-40 (N-219). For the leading harmonic polynomial `H` of degree `L`, the binary form
`P(t) = H(N(t))` satisfies (14) and the logarithmic form of (13) (`BinaryForms`). Here we finish
note §12: `H` is invariant under the rotations about a real axis `e`.

* `rootMultiplicity_eq`: **counting the roots.** If `G = (2L−1)P'² − 2L P P''` and
  `L P G' = 2(L−1) G P'`, every root of `P ≠ 0` has multiplicity `L` or `2L`. Writing
  `P = (t−a)^(s+1) Q`, `G = (t−a)^(2s) B` with `B(a) = r(2L−r) Q(a)²`, and the equation at `a`
  reads `2 B(a) Q(a) (r − L) = 0`.
* `exists_eq_C_mul_pow`: then `P = κ q^L` with `deg q ≤ 2`, since `deg P ≤ 2L`.
* `exists_Nt_comb`: a quadratic `q` is `e · N(t)` for a complex vector `e`.
* `rotGen e F = (e × x) · ∇F`: the infinitesimal rotation about `e`. It is a derivation,
  commutes with the Laplacian (`laplacian_rotGen`) and kills `e · x` and `x · x`.
* `exists_axis`: **§12.** For a nonzero harmonic homogeneous `H` with `Z = 0` there is a real
  `e ≠ 0` with `rotGen e H = 0`. Proof: `H − κ (e·x)^L` vanishes on the cone, so equals `S R`;
  then `rotGen e H = S · rotGen e R` is harmonic, hence zero by Fischer disjointness. The real
  and imaginary parts of `e` both annihilate the real polynomial `H`, and one is nonzero.
* `VacuumField.leading_axisymmetric`: the same for the leading multipole of a decaying vacuum
  field that is weakly quasisymmetric on an open set (with `leading_null_cone`).

The note's antipodal pairing of roots is not needed: a complex axis already yields a real one.
-/

open MvPolynomial Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.NullCone

open Matrix

local notation "d" => Polynomial.derivative

/-! ## Counting the roots -/

theorem u_mul_deriv_pow (u B : ℂ[X]) (hu : d u = 1) (s : ℕ) :
    u * d (u ^ s * B) = u ^ s * ((s : ℂ[X]) * B + u * d B) := by
  rw [derivative_mul, derivative_pow, hu]
  cases s with
  | zero => simp
  | succ n => simp [pow_succ]; ring

/-- **Counting the roots.** Every root of a solution `P ≠ 0` of (14) and of the logarithmic form
of (13) has multiplicity `L` or `2L`. -/
theorem rootMultiplicity_eq (L : ℕ) (P G : ℂ[X])
    (hG : G = (2 * (L : ℂ[X]) - 1) * d P ^ 2 - 2 * (L : ℂ[X]) * P * d (d P))
    (hode : (L : ℂ[X]) * P * d G = 2 * ((L : ℂ[X]) - 1) * G * d P)
    (hP : P ≠ 0) (a : ℂ) (ha : P.IsRoot a) :
    P.rootMultiplicity a = L ∨ P.rootMultiplicity a = 2 * L := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have hr : 0 < P.rootMultiplicity a := (rootMultiplicity_pos hP).2 ha
  set r := P.rootMultiplicity a with hrdef
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [hs] at hPQ
  have hQ0 : Q.eval a ≠ 0 := by
    intro h; exact hQ (dvd_iff_isRoot.2 h)
  set u : ℂ[X] := Polynomial.X - Polynomial.C a
  have hu : d u = 1 := by simp [u]
  have hua : u.eval a = 0 := by simp [u]
  have hu0 : u ≠ 0 := X_sub_C_ne_zero a
  set A : ℂ[X] := ((s : ℂ[X]) + 1) * Q + u * d Q
  have hdP : d P = u ^ s * A := by
    rw [hPQ, derivative_mul, derivative_pow, hu]
    simp only [A, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast, add_tsub_cancel_right]
    ring
  have hPP : u * d (d P) = u ^ s * ((s : ℂ[X]) * A + u * d A) := by
    rw [hdP]; exact u_mul_deriv_pow u A hu s
  set B : ℂ[X] := (2 * (L : ℂ[X]) - 1) * A ^ 2 - 2 * (L : ℂ[X]) * Q * ((s : ℂ[X]) * A + u * d A)
  have hGB : G = u ^ (2 * s) * B := by
    have : u * G = u * (u ^ (2 * s) * B) := by
      rw [hG]
      have e1 : u * (P * d (d P)) = u ^ (s + 1) * Q * (u * d (d P)) := by rw [hPQ]; ring
      linear_combination (2 * (L : ℂ[X]) - 1) * u * (d P + u ^ s * A) * hdP -
        2 * (L : ℂ[X]) * e1 - 2 * (L : ℂ[X]) * u ^ (s + 1) * Q * hPP
    exact mul_left_cancel₀ hu0 this
  have hdG : u * d G = u ^ (2 * s) * ((((2 * s : ℕ) : ℂ[X])) * B + u * d B) := by
    rw [hGB]; exact u_mul_deriv_pow u B hu (2 * s)
  have key : u ^ (3 * s + 1) * ((L : ℂ[X]) * Q * ((((2 * s : ℕ) : ℂ[X])) * B + u * d B)) =
      u ^ (3 * s + 1) * (2 * ((L : ℂ[X]) - 1) * B * A) := by
    have := congrArg (u * ·) hode
    have e2 : u * ((L : ℂ[X]) * P * d G) = (L : ℂ[X]) * u ^ (s + 1) * Q * (u * d G) := by
      rw [hPQ]; ring
    have e3 : u * (2 * ((L : ℂ[X]) - 1) * G * d P) =
        2 * ((L : ℂ[X]) - 1) * (u ^ (2 * s) * B) * (u * (u ^ s * A)) := by
      rw [hGB, hdP]; ring
    rw [e2, e3, hdG] at this
    linear_combination this
  have key' := congrArg (Polynomial.eval a) (mul_left_cancel₀ (pow_ne_zero _ hu0) key)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_natCast,
    Polynomial.eval_ofNat, Polynomial.eval_one, hua, zero_mul, add_zero, B, A,
    Polynomial.eval_pow] at key'
  push_cast at key'
  have hfac : (Q.eval a) ^ 3 * (((s : ℂ) + 1) * (2 * L - (s + 1))) * ((s : ℂ) + 1 - L) = 0 := by
    linear_combination key' / 2
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h) hQ0
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by exact_mod_cast Nat.succ_ne_zero s)
      · right; rw [hs]; exact_mod_cast (sub_eq_zero.1 h).symm
  · left; rw [hs]; exact_mod_cast sub_eq_zero.1 h

/-- If every root has multiplicity `L` or `2L` and `deg P ≤ 2L`, then `P = κ q^L` with
`deg q ≤ 2`. -/
theorem exists_eq_C_mul_pow {L : ℕ} (hL : 1 ≤ L) (P : ℂ[X]) (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ 2 * L)
    (hm : ∀ a, P.IsRoot a → P.rootMultiplicity a = L ∨ P.rootMultiplicity a = 2 * L) :
    ∃ κ : ℂ, ∃ q : ℂ[X], P = Polynomial.C κ * q ^ L ∧ q.natDegree ≤ 2 ∧ q ≠ 0 := by
  classical
  set m := P.roots
  have hcount : ∀ a ∈ m.toFinset, m.count a / L * L = m.count a := by
    intro a ha
    rw [Multiset.mem_toFinset, mem_roots hP] at ha
    rw [count_roots]
    rcases hm a ha with h | h <;> rw [h]
    · rw [Nat.div_self (by omega), one_mul]
    · rw [Nat.mul_div_cancel _ (by omega)]
  set q : ℂ[X] := ∏ a ∈ m.toFinset, (Polynomial.X - Polynomial.C a) ^ (m.count a / L)
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)
  refine ⟨P.leadingCoeff, q, ?_, ?_, hq0⟩
  · conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := P))]
    congr 1
    rw [Finset.prod_multiset_map_count, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a ha => ?_
    rw [← pow_mul, hcount a ha]
  · have hdq : q.natDegree = ∑ a ∈ m.toFinset, m.count a / L := by
      rw [natDegree_prod _ _ fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a)]
      simp [natDegree_pow]
    have hsum : (∑ a ∈ m.toFinset, m.count a / L) * L = P.natDegree := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hcount, Multiset.toFinset_sum_count_eq,
        IsAlgClosed.card_roots_eq_natDegree]
    rw [hdq]
    by_contra h
    push Not at h
    have : 3 * L ≤ (∑ a ∈ m.toFinset, m.count a / L) * L := Nat.mul_le_mul_right L h
    omega

/-! ## Quadratics as linear forms on the conic -/

theorem natDegree_Nt_le (i : Fin 3) : (Nt i).natDegree ≤ 2 := by
  fin_cases i <;> simp only [Nt, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
  · exact natDegree_X_le.trans (by norm_num)
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_X_pow_le 2
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_X_pow_le 2

/-- `deg H(N(t)) ≤ 2L` for `H` homogeneous of degree `L`. -/
theorem natDegree_onN_le {F : Poly} {n : ℕ} (hF : F.IsHomogeneous n) :
    (onN F).natDegree ≤ 2 * n := by
  rw [onN, F.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]
  refine (natDegree_prod_le _ _).trans ?_
  have hdeg : ∑ i ∈ m.support, m i = n := by
    have := hF (MvPolynomial.mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  calc ∑ i ∈ m.support, (Nt i ^ m i).natDegree
      ≤ ∑ i ∈ m.support, 2 * m i :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans (by
          rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (natDegree_Nt_le i))
    _ = 2 * n := by rw [← Finset.mul_sum, hdeg]

/-- Every polynomial of degree at most two is `e · N(t)`. -/
theorem exists_Nt_comb (q : ℂ[X]) (hq : q.natDegree ≤ 2) :
    ∃ e : Fin 3 → ℂ, q = ∑ i, Polynomial.C (e i) * Nt i := by
  refine ⟨![q.coeff 1, q.coeff 0 - q.coeff 2, -Complex.I * (q.coeff 0 + q.coeff 2)], ?_⟩
  conv_lhs => rw [as_sum_range' q 3 (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_three, Nt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, pow_one, zero_add]
  have hI : Polynomial.C (-Complex.I * (q.coeff 0 + q.coeff 2)) * Polynomial.C (Complex.I / 2) =
      Polynomial.C (q.coeff 0 + q.coeff 2) * Polynomial.C (1 / 2) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]; congr 1
    linear_combination -(q.coeff 0 + q.coeff 2) / 2 * Complex.I_sq
  rw [← mul_assoc (Polynomial.C (-Complex.I * _)), hI]
  have hc : Polynomial.C (1 / 2 : ℂ) * 2 = 1 := by
    rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
  simp only [map_sub, map_add]
  linear_combination
    (-(Polynomial.C (q.coeff 0) + Polynomial.X ^ 2 * Polynomial.C (q.coeff 2))) * hc

/-! ## The rotation generator -/

section Rot

variable {R : Type*} [CommRing R]

/-- The rotation generator `(e × x) · ∇` about `e`. -/
def rotGen (e : Fin 3 → R) (F : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  (MvPolynomial.C (e 1) * MvPolynomial.X 2 - MvPolynomial.C (e 2) * MvPolynomial.X 1) * pderiv 0 F +
    (MvPolynomial.C (e 2) * MvPolynomial.X 0 - MvPolynomial.C (e 0) * MvPolynomial.X 2) *
      pderiv 1 F +
    (MvPolynomial.C (e 0) * MvPolynomial.X 1 - MvPolynomial.C (e 1) * MvPolynomial.X 0) * pderiv 2 F

/-- The linear form `e · x`. -/
def linF (e : Fin 3 → R) : MvPolynomial (Fin 3) R := ∑ i, MvPolynomial.C (e i) * MvPolynomial.X i

theorem rotGen_add (e : Fin 3 → R) (F G : MvPolynomial (Fin 3) R) :
    rotGen e (F + G) = rotGen e F + rotGen e G := by
  simp only [rotGen, map_add]; ring

theorem rotGen_mul (e : Fin 3 → R) (F G : MvPolynomial (Fin 3) R) :
    rotGen e (F * G) = F * rotGen e G + G * rotGen e F := by
  simp only [rotGen, Derivation.leibniz, smul_eq_mul]; ring

theorem rotGen_C (e : Fin 3 → R) (a : R) : rotGen e (MvPolynomial.C a) = 0 := by
  simp [rotGen]

theorem rotGen_pow (e : Fin 3 → R) (F : MvPolynomial (Fin 3) R) (n : ℕ) :
    rotGen e (F ^ n) = (n : MvPolynomial (Fin 3) R) * F ^ (n - 1) * rotGen e F := by
  simp only [rotGen, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; ring

theorem rotGen_linF (e : Fin 3 → R) : rotGen e (linF e) = 0 := by
  simp [rotGen, linF, Fin.sum_univ_three, pderiv_X]; ring

theorem rotGen_normSq (e : Fin 3 → R) : rotGen e (normSq (Fin 3) R) = 0 := by
  simp [rotGen, normSq_def, Fin.sum_univ_three, pderiv_X]; ring

theorem laplacian_pderiv (k : Fin 3) (F : MvPolynomial (Fin 3) R) :
    MvPolynomial.laplacian (pderiv k F) = pderiv k (MvPolynomial.laplacian F) := by
  simp only [laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm i k F, pderiv_comm i k (pderiv i F)]

/-- **The rotation generator commutes with the Laplacian.** -/
theorem laplacian_rotGen (e : Fin 3 → R) (F : MvPolynomial (Fin 3) R) :
    MvPolynomial.laplacian (rotGen e F) = rotGen e (MvPolynomial.laplacian F) := by
  simp only [rotGen, map_add, laplacian_mul, ← laplacian_pderiv, Fin.sum_univ_three, map_sub,
    laplacian_C, laplacian_X, Derivation.leibniz, smul_eq_mul, pderiv_X, pderiv_C,
    Pi.single_apply]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_zero, mul_one, zero_mul,
    add_zero, zero_add, sub_zero, zero_sub, neg_mul]
  rw [pderiv_comm 1 0, pderiv_comm 2 0, pderiv_comm 2 1]
  ring

end Rot

/-! ## Real and imaginary parts -/

theorem rotGen_map_complex (e : Fin 3 → ℂ) (H : Poly) :
    rotGen e (MvPolynomial.map (algebraMap ℝ ℂ) H) =
      MvPolynomial.map (algebraMap ℝ ℂ) (rotGen (fun i => (e i).re) H) +
        MvPolynomial.C Complex.I *
          MvPolynomial.map (algebraMap ℝ ℂ) (rotGen (fun i => (e i).im) H) := by
  have he : ∀ i, MvPolynomial.C (e i) = (MvPolynomial.C (((e i).re : ℝ) : ℂ) +
      MvPolynomial.C Complex.I * MvPolynomial.C (((e i).im : ℝ) : ℂ) :
        MvPolynomial (Fin 3) ℂ) := fun i => by
    rw [← map_mul, ← map_add, mul_comm, Complex.re_add_im]
  simp only [rotGen, he, map_add, map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
    pderiv_map, Complex.coe_algebraMap]
  ring

theorem eq_zero_of_map_add_I_mul {A B : Poly}
    (h : MvPolynomial.map (algebraMap ℝ ℂ) A +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) B = 0) : A = 0 ∧ B = 0 := by
  have hc : ∀ m, (A.coeff m : ℂ) + Complex.I * (B.coeff m : ℂ) = 0 := fun m => by
    have := congrArg (fun p : MvPolynomial (Fin 3) ℂ => p.coeff m) h
    simpa [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] using this
  constructor <;> ext m <;> have := Complex.ext_iff.1 (hc m)
  · simpa using this.1
  · simpa using this.2

/-! ## The axis -/

theorem eval_aeval_Nt (F : MvPolynomial (Fin 3) ℂ) (t : ℂ) :
    (MvPolynomial.aeval Nt F).eval t = MvPolynomial.eval (Nc t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp [Nt, Nc] <;> ring

theorem aeval_Nt_linF (e : Fin 3 → ℂ) :
    MvPolynomial.aeval Nt (linF e) = ∑ i, Polynomial.C (e i) * Nt i := by
  simp [linF]

theorem isHomogeneous_linF (e : Fin 3 → ℂ) : (linF e).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using (isHomogeneous_C (Fin 3) (e i)).mul (isHomogeneous_X ℂ i)

/-- **§12: the leading multipole is axisymmetric.** A nonzero harmonic homogeneous polynomial
`H` whose vector `Z` of (13) vanishes is annihilated by the rotation generator about some real
axis `e ≠ 0`. -/
theorem exists_axis {L : ℕ} {H : Poly} (hH : H.IsHomogeneous L)
    (hΔ : MvPolynomial.laplacian H = 0) (hH0 : H ≠ 0) (hZ : Zp L H = 0) :
    ∃ e : Fin 3 → ℝ, e ≠ 0 ∧ rotGen e H = 0 := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    refine ⟨Pi.single 0 1, by simp [funext_iff], ?_⟩
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hH
    rw [hH]; exact rotGen_C _ _
  -- the binary form
  set P := onN H with hPdef
  have hP : P ≠ 0 := by
    intro h0
    exact hH0 (eq_zero_of_Nc hH hΔ fun t => by rw [← eval_onN, ← hPdef, h0, Polynomial.eval_zero])
  set G := (2 * (L : ℂ[X]) - 1) * onN (Gp H) with hGdef
  have hG : G = (2 * (L : ℂ[X]) - 1) * d P ^ 2 - 2 * (L : ℂ[X]) * P * d (d P) :=
    fourteen hH hΔ
  have hode : (L : ℂ[X]) * P * d G = 2 * ((L : ℂ[X]) - 1) * G * d P := by
    have h := odeW_eq_zero hH hΔ hH0 hZ
    simp only [odeW] at h
    have hdG : d G = (2 * (L : ℂ[X]) - 1) * d (onN (Gp H)) := by
      simp [hGdef, derivative_mul]
    rw [hdG]
    linear_combination (2 * (L : ℂ[X]) - 1) * h
  obtain ⟨κ, q, hPq, hq2, hq0⟩ := exists_eq_C_mul_pow hL P hP (natDegree_onN_le hH)
    (rootMultiplicity_eq L P G hG hode hP)
  obtain ⟨e, he⟩ := exists_Nt_comb q hq2
  have he0 : e ≠ 0 := by
    rintro rfl; apply hq0; simp [he]
  -- `H − κ (e·x)^L` vanishes on the cone
  set Hc := MvPolynomial.map (algebraMap ℝ ℂ) H with hHc
  set F := Hc - MvPolynomial.C κ * linF e ^ L with hF
  have hFhom : F.IsHomogeneous L := by
    refine (hH.map _).sub ?_
    simpa using (isHomogeneous_C (Fin 3) κ).mul ((isHomogeneous_linF e).pow L)
  have hFN : ∀ t, MvPolynomial.eval (Nc t) F = 0 := fun t => by
    rw [← eval_aeval_Nt]
    have : MvPolynomial.aeval Nt F = 0 := by
      rw [hF, map_sub, map_mul, map_pow, aeval_Nt_linF, ← he, MvPolynomial.aeval_C, hHc,
        MvPolynomial.aeval_map_algebraMap, ← onN, ← hPdef, hPq, Polynomial.algebraMap_apply]
      simp
    rw [this, Polynomial.eval_zero]
  obtain ⟨Rq, hRq⟩ := Sc_dvd_of_Nc hFhom hFN
  -- the rotation generator kills `Hc`
  have hrot : rotGen e Hc = Sc * rotGen e Rq := by
    have hHc' : Hc = Sc * Rq + MvPolynomial.C κ * linF e ^ L := by
      rw [← hRq, hF]; ring
    rw [hHc', rotGen_add, rotGen_mul, rotGen_mul, rotGen_pow, rotGen_linF, rotGen_C,
      ← normSq_complex, rotGen_normSq]
    ring
  have hΔrot : MvPolynomial.laplacian (normSq (Fin 3) ℂ * rotGen e Rq) = 0 := by
    rw [normSq_complex, ← hrot, laplacian_rotGen, hHc, laplacian_map_complex, hΔ, map_zero]
    simp [rotGen]
  have hR0 := eq_zero_of_laplacian_normSq_mul_eq_zero hΔrot
  have hzero : rotGen e Hc = 0 := by rw [hrot, hR0, mul_zero]
  rw [hHc, rotGen_map_complex] at hzero
  obtain ⟨hre, him⟩ := eq_zero_of_map_add_I_mul hzero
  by_cases hr : (fun i => (e i).re) = 0
  · refine ⟨fun i => (e i).im, ?_, him⟩
    intro hi
    apply he0
    funext i
    exact Complex.ext (congrFun hr i) (congrFun hi i)
  · exact ⟨_, hr, hre⟩

section Field

open Metric InnerProductSpace PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open scoped RealInnerProductSpace Gradient

/-- The same, with the rank identity `R(B) = 0` on `D` as hypothesis in place of weak
quasisymmetry. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_axisymmetric_of_rank {D : Set Space}
    {B : Space → Space} (hB : PlasmaLean.Vacuum.VacuumField D B) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ) (H : Poly) (e : Fin 3 → ℝ),
      1 ≤ l ∧ (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      H.IsHomogeneous (l - 1) ∧ MvPolynomial.laplacian H = 0 ∧ H ≠ 0 ∧ e ≠ 0 ∧
      rotGen e H = 0 ∧ (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧ ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        ∇ (leadPot (p l)) x = multipole (p l) x ∧
        ⟪x, p l (fun _ => x)⟫ = ‖x‖ ^ 2 * MvPolynomial.eval x H := by
  obtain ⟨p, l, ρ, H, hl, hu, hH, hΔ, hH0, hZ, hlow, hall⟩ :=
    hB.leading_null_cone_of_rank hR hext hdec hne hrank
  obtain ⟨e, he0, he⟩ := exists_axis hH hΔ hH0 hZ
  exact ⟨p, l, ρ, H, e, hl, hu, hH, hΔ, hH0, he0, he, hlow, hall⟩

/-- **§12 for the field.** For a decaying vacuum field, weakly quasisymmetric on an open set, the
leading potential is `Φ₀ = −l⁻¹ H ‖x‖^(−(2L+1))` with `H` a nonzero harmonic polynomial,
homogeneous of degree `L = l − 1`, annihilated by the infinitesimal rotation about a real axis
`e ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.leading_axisymmetric {D T : Set Space}
    {B ξ : Space → Space} {ψ : Space → ℝ} (hB : PlasmaLean.Vacuum.VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ (p : FormalMultilinearSeries ℝ Space Space) (l : ℕ) (ρ : ℝ) (H : Poly) (e : Fin 3 → ℝ),
      1 ≤ l ∧ (∃ (u : Space → Space) (r : ENNReal), HasFPowerSeriesOnBall u p 0 r ∧
        ∀ x : Space, R < ‖x‖ → ‖x‖⁻¹ • u (Potential.inv x) = B x) ∧
      H.IsHomogeneous (l - 1) ∧ MvPolynomial.laplacian H = 0 ∧ H ≠ 0 ∧ e ≠ 0 ∧
      rotGen e H = 0 ∧ (∀ k < l, ∀ y, p k (fun _ => y) = 0) ∧ ∀ x : Space, ρ < ‖x‖ →
        HasSum (fun k => ‖x‖⁻¹ • p k (fun _ => Potential.inv x)) (B x) ∧
        ∇ (leadPot (p l)) x = multipole (p l) x ∧
        ⟪x, p l (fun _ => x)⟫ = ‖x‖ ^ 2 * MvPolynomial.eval x H :=
  hB.leading_axisymmetric_of_rank hR hext hdec hne
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ)

end Field

end PlasmaLean.Fields.NullCone
