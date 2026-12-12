/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleModesCore
public import PlasmaLean.Theory.Fields.MultipoleOrders

/-!
# From the field rank identity to the polynomial core (note §13–15, assembly)

Part of Q-40 (N-219), step (E) of the assembly.

* `map_lin1`, `lin1_eq_Lam`: the complexified `τ`-linear part of the real symbolic rank
  numerator is `Lam`.
* `lam_eq_of_rankLin`: equal linearized rank forms of multipole fields `Bf` far out give equal
  `Lam`.
* `conj_Bf`: conjugating the field `Bf L F` by a linear isometry with matrix `Q` gives
  `Bf L (lsub Q F)`.
* `matIso`: the linear isometry of an orthogonal matrix; `rotZ θ`, the rotation about the
  `z`-axis, and `hhIso n`, minus the reflection in the plane orthogonal to a unit vector `n`;
  both preserve the cross product.
* `rotGen_lsub`: transport of the infinitesimal rotation by such a matrix.
-/

open MvPolynomial
open scoped Polynomial RealInnerProductSpace Gradient

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open PlasmaLean.Fields.NullCone (hgradR detV Bf BV Vsym lin1 Sp evv Poly)

/-! ## Complexification of the linear part -/

theorem coeff_lin1 (m : Fin 3 →₀ ℕ) (D : MvPolynomial (Fin 3) (Polynomial ℝ)) :
    (lin1 D).coeff m = (D.coeff m).coeff 1 := by
  rw [lin1, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Polynomial.coeff_zero]

theorem map_lin1 (D : MvPolynomial (Fin 3) (Polynomial ℝ)) :
    map Complex.ofRealHom (lin1 D) = snd (map (Polynomial.mapRingHom Complex.ofRealHom) D) := by
  ext m
  rw [coeff_snd, MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_lin1,
    Polynomial.coe_mapRingHom, Polynomial.coeff_map]

theorem map_Vsym (V0 V1 : Fin 3 → Poly) :
    (fun i => map (Polynomial.mapRingHom Complex.ofRealHom) (Vsym V0 V1 i)) =
      VsymC (fun i => map Complex.ofRealHom (V0 i)) fun i => map Complex.ofRealHom (V1 i) := by
  have h : (Polynomial.mapRingHom Complex.ofRealHom).comp Polynomial.C =
      Polynomial.C.comp Complex.ofRealHom := RingHom.ext fun c => by simp
  funext i
  simp only [Vsym, VsymC, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, h]
  simp

theorem map_normSq' : map Complex.ofRealHom Sp = normSq (Fin 3) ℂ := by
  simp [Sp, normSq_def]

/-- **The complexified linear part is `Lam`.** -/
theorem lin1_eq_Lam (L j : ℕ) (H F : Poly) :
    map Complex.ofRealHom (lin1 (detV (2 * (L + j) + 3)
      (Vsym (fun i => Sp ^ j * hgradR (2 * L + 1) H i) (hgradR (2 * (L + j) + 1) F)))) =
      Lam L j (map Complex.ofRealHom H) (map Complex.ofRealHom F) := by
  rw [map_lin1, NullCone.map_detV, map_Vsym, Lam]
  congr 3
  · funext i
    rw [map_mul, map_pow, map_normSq', congrFun (NullCone.map_hgradR _ _ _) i]
  · exact NullCone.map_hgradR _ _ _

/-! ## Multipole fields as `BV` fields with a common exponent -/

open Filter Topology in
theorem rankLin_congr {B₁ B₂ C₁ C₂ : Space → Space} {x : Space} (hB : B₁ =ᶠ[𝓝 x] B₂)
    (hC : C₁ =ᶠ[𝓝 x] C₂) : rankLin B₁ C₁ x = rankLin B₂ C₂ x := by
  simp only [rankLin]
  congr 1
  funext τ
  apply rankForm_congr
  filter_upwards [hB, hC] with y h1 h2
  rw [h1, h2]

theorem Bf_eq_BV_pow (L j : ℕ) (H : Poly) {y : Space} (hy : y ≠ 0) :
    Bf L H y = BV (2 * (L + j) + 3) (fun i => Sp ^ j * hgradR (2 * L + 1) H i) y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hp : ‖y‖ ^ (-((2 * L + 3 : ℕ) : ℝ)) =
      ‖y‖ ^ (-((2 * (L + j) + 3 : ℕ) : ℝ)) * (‖y‖ ^ 2) ^ j := by
    rw [← pow_mul, ← Real.rpow_natCast ‖y‖ (2 * j), ← Real.rpow_add hn]
    congr 1
    push_cast; ring
  ext i
  simp only [Bf, BV, PiLp.smul_apply, NullCone.evv_apply, smul_eq_mul, map_mul, map_pow,
    NullCone.eval_Sp, ← NullCone.hgrad_H, NullCone.hgradR_eq, hp]
  ring

theorem Bf_eq_BV (L : ℕ) (F : Poly) :
    Bf L F = BV (2 * L + 3) (hgradR (2 * L + 1) F) := by
  funext y
  rw [Bf, BV, ← NullCone.hgrad_H, NullCone.hgradR_eq]

open Filter Topology in
/-- **Equal linearized rank forms far out give equal `Lam`.** -/
theorem lam_eq_of_rankLin {L j : ℕ} {H F G : Poly} {ρ : ℝ}
    (h : ∀ x : Space, ρ < ‖x‖ →
      rankLin (Bf L H) (Bf (L + j) F) x = rankLin (Bf L H) (Bf (L + j) G) x) :
    Lam L j (map Complex.ofRealHom H) (map Complex.ofRealHom F) =
      Lam L j (map Complex.ofRealHom H) (map Complex.ofRealHom G) := by
  set e := 2 * (L + j) + 3
  set V0 : Fin 3 → Poly := fun i => Sp ^ j * hgradR (2 * L + 1) H i
  have hB : ∀ x : Space, x ≠ 0 → ∀ K : Poly,
      rankLin (Bf L H) (Bf (L + j) K) x = rankLin (BV e V0) (BV e (hgradR (2 * (L + j) + 1) K)) x :=
    fun x hx K => by
    refine rankLin_congr ?_ (by rw [Bf_eq_BV])
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Bf_eq_BV_pow L j H hy
  have key : lin1 (detV e (Vsym V0 (hgradR (2 * (L + j) + 1) F))) -
      lin1 (detV e (Vsym V0 (hgradR (2 * (L + j) + 1) G))) = 0 := by
    refine NullCone.poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hx; exact absurd hx (not_lt.mpr (le_max_right _ _))
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have h1 := h x ((le_max_left _ _).trans_lt hx)
    rw [hB x hx0, hB x hx0, NullCone.rankLin_BV _ _ _ hx0, NullCone.rankLin_BV _ _ _ hx0] at h1
    have hc : ‖x‖ ^ (-((2 * e : ℕ) : ℝ) - 2) * ‖x‖ ^ (-((3 * e + 2 : ℕ) : ℝ) - 2) *
        ‖x‖ ^ (-((4 * e + 4 : ℕ) : ℝ) - 2) ≠ 0 := by positivity
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ hc h1
  rw [sub_eq_zero] at key
  rw [← lin1_eq_Lam, ← lin1_eq_Lam, key]

/-! ## Linear isometries of orthogonal matrices -/

open Matrix

/-- The linear equivalence `y ↦ Q y` of an orthogonal matrix. -/
def matLE (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) :
    Space ≃ₗ[ℝ] Space where
  toFun y := WithLp.toLp 2 (Q *ᵥ WithLp.ofLp y)
  invFun y := WithLp.toLp 2 (Qᵀ *ᵥ WithLp.ofLp y)
  map_add' a b := by ext i; simp [Matrix.mulVec_add]
  map_smul' c a := by ext i; simp [Matrix.mulVec_smul]
  left_inv y := by ext i; simp [Matrix.mulVec_mulVec, hQ]
  right_inv y := by ext i; simp [Matrix.mulVec_mulVec, hQ']

/-- The linear isometry `y ↦ Q y` of an orthogonal matrix. -/
def matIso (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1) :
    Space ≃ₗᵢ[ℝ] Space :=
  (matLE Q hQ hQ').isometryOfInner fun x y => by
    simp only [matLE, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ]

theorem matIso_ofLp (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (y : Space) : WithLp.ofLp (matIso Q hQ hQ' y) = Q *ᵥ WithLp.ofLp y := rfl

theorem matIso_cross {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hc : ∀ a b : Fin 3 → ℝ, Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b)) (a b : Space) :
    matIso Q hQ hQ' (cross a b) = cross (matIso Q hQ hQ' a) (matIso Q hQ hQ' b) := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  change Q *ᵥ (WithLp.ofLp a ⨯₃ WithLp.ofLp b) = (Q *ᵥ WithLp.ofLp a) ⨯₃ (Q *ᵥ WithLp.ofLp b)
  exact hc _ _

/-! ## Conjugation of multipole fields -/

theorem Bf_zero (L : ℕ) (F : Poly) : Bf L F 0 = 0 := by
  have h : (-((2 * L + 3 : ℕ) : ℝ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [Bf, norm_zero, Real.zero_rpow h, zero_smul]

/-- **Conjugating `Bf L F` by a linear isometry with matrix `Q`** substitutes `Q` into `F`. -/
theorem conj_Bf (ρ : Space ≃ₗᵢ[ℝ] Space) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : ∀ y : Space, WithLp.ofLp (ρ y) = Q *ᵥ WithLp.ofLp y) (L : ℕ) (F : Poly) (y : Space) :
    ρ.symm (Bf L F (ρ y)) = Bf L (lsub Q F) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Bf_zero]
  have hρy : ρ y ≠ 0 := by simpa using hy
  rw [← NullCone.gradient_pot L (lsub Q F) hy, ← NullCone.gradient_pot L F hρy]
  have h : (fun z : Space => ‖z‖ ^ (-((2 * L + 1 : ℕ) : ℝ)) * eval z (lsub Q F)) =
      fun z => (fun w : Space => ‖w‖ ^ (-((2 * L + 1 : ℕ) : ℝ)) * eval w F) (ρ z) := by
    funext z
    beta_reduce
    rw [eval_lsub, LinearIsometryEquiv.norm_map, hQ]
  rw [h]
  exact (QSRank.gradient_comp_rot ρ _ y).symm

/-! ## Rotations about the `z`-axis -/

theorem rzR_cross (θ : ℝ) (a b : Fin 3 → ℝ) :
    rzR θ *ᵥ (a ⨯₃ b) = (rzR θ *ᵥ a) ⨯₃ (rzR θ *ᵥ b) := by
  ext i
  fin_cases i <;>
    simp only [mulVec, dotProduct, rzR, Fin.zero_eta, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.sum_univ_three, cons_val_one, neg_mul, cons_val, zero_mul, add_zero, cons_mulVec, one_mul,
      zero_add, empty_mulVec, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | ring1
    | linear_combination (a 0 * b 1 - a 1 * b 0) * Real.cos_sq_add_sin_sq θ
    | linear_combination (a 1 * b 0 - a 0 * b 1) * Real.cos_sq_add_sin_sq θ

theorem rzR_orth (θ : ℝ) : (rzR θ)ᵀ * rzR θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rzR, transpose_of, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.mul_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_three,
      cons_val_one, cons_val, mul_zero, add_zero, one_apply_eq, mul_neg, neg_mul, neg_neg, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_one, Fin.reduceEq, zero_mul,
      neg_zero, zero_add] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq θ

theorem rzR_orth' (θ : ℝ) : rzR θ * (rzR θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rzR, transpose_of, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      Matrix.mul_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_three,
      cons_val_one, cons_val, mul_zero, add_zero, one_apply_eq, mul_neg, neg_mul, neg_neg, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne, mul_one, Fin.reduceEq, zero_mul,
      neg_zero, zero_add] <;>
    first
    | ring1
    | linear_combination Real.cos_sq_add_sin_sq θ

/-- The rotation by `θ` about the `z`-axis. -/
def rotZ (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space := matIso (rzR θ) (rzR_orth θ) (rzR_orth' θ)

theorem rotZ_cross (θ : ℝ) (a b : Space) : rotZ θ (cross a b) = cross (rotZ θ a) (rotZ θ b) :=
  matIso_cross _ _ (rzR_cross θ) a b

/-! ## A rotation taking the `z`-axis to a given axis -/

/-- `2 n nᵀ − 1`, minus the reflection in the plane orthogonal to `n`. -/
def hh (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => 2 * n i * n j - if i = j then 1 else 0

theorem hh_orth {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : (hh n)ᵀ * hh n = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply,
      transpose_apply, hh, Fin.sum_univ_three, ↓reduceIte, one_ne_zero, zero_ne_one, sub_zero,
      Fin.reduceEq, one_apply_eq, ne_eq, not_false_eq_true, one_apply_ne] <;>
    first
    | linear_combination 4 * n 0 * n 0 * hn | linear_combination 4 * n 0 * n 1 * hn
    | linear_combination 4 * n 0 * n 2 * hn | linear_combination 4 * n 1 * n 1 * hn
    | linear_combination 4 * n 1 * n 2 * hn | linear_combination 4 * n 2 * n 2 * hn

theorem hh_transpose (n : Fin 3 → ℝ) : (hh n)ᵀ = hh n := by
  ext i j
  simp only [hh, Matrix.transpose_apply, eq_comm (a := i)]
  ring

theorem hh_orth' {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : hh n * (hh n)ᵀ = 1 := by
  have h := hh_orth hn
  rw [hh_transpose] at h ⊢
  exact h

theorem hh_cross {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (a b : Fin 3 → ℝ) :
    hh n *ᵥ (a ⨯₃ b) = (hh n *ᵥ a) ⨯₃ (hh n *ᵥ b) := by
  ext i
  fin_cases i <;>
    simp only [mulVec, dotProduct, hh, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
      cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.sum_univ_three, ↓reduceIte,
      cons_val_zero, zero_ne_one, one_ne_zero, sub_zero, cons_val_one, Fin.reduceEq, cons_val] <;>
    first
    | linear_combination 2 * (a 1 * b 2 - a 2 * b 1) * hn
    | linear_combination -2 * (a 1 * b 2 - a 2 * b 1) * hn
    | linear_combination 2 * (a 2 * b 0 - a 0 * b 2) * hn
    | linear_combination -2 * (a 2 * b 0 - a 0 * b 2) * hn
    | linear_combination 2 * (a 0 * b 1 - a 1 * b 0) * hn

/-- **A rotation taking the `z`-axis to the line of `e ≠ 0`.** -/
theorem exists_frame {e : Fin 3 → ℝ} (he : e ≠ 0) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (_ : Qᵀ * Q = 1) (_ : Q * Qᵀ = 1) (t : ℝ),
      (∀ a b : Fin 3 → ℝ, Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b)) ∧ Q *ᵥ ![0, 0, 1] = t • e := by
  set N := e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 with hN
  have hN0 : 0 < N := by
    by_contra hle
    apply he
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2)]
  set s := Real.sqrt N with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hN0
  have hss : s ^ 2 = N := Real.sq_sqrt hN0.le
  by_cases h : s + e 2 = 0
  · refine ⟨1, by simp, by simp, -1 / s, fun a b => by simp, ?_⟩
    have h01 : e 0 ^ 2 + e 1 ^ 2 = 0 := by
      have : e 2 = -s := by linarith
      nlinarith
    have h0 : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have h1 : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    ext i
    have h2 : e 2 = -s := by linarith
    fin_cases i <;> simp [h0, h1, h2]
    field_simp
  · have hpos : 0 < s + e 2 := by
      have : |e 2| ≤ s := Real.abs_le_sqrt (by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)])
      have := neg_abs_le (e 2)
      rcases (by linarith : 0 ≤ s + e 2).lt_or_eq with h' | h'
      · exact h'
      · exact absurd h'.symm h
    set M := 2 * s * (s + e 2) with hM
    have hM0 : 0 < M := by positivity
    set r := Real.sqrt M with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hM0
    have hrr : r ^ 2 = M := Real.sq_sqrt hM0.le
    set n : Fin 3 → ℝ := ![e 0 / r, e 1 / r, (e 2 + s) / r] with hn
    have hn1 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      simp only [hn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      nlinarith
    refine ⟨hh n, hh_orth hn1, hh_orth' hn1, 1 / s, hh_cross hn1, ?_⟩
    ext i
    fin_cases i <;>
      simp [hh, hn, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;>
      rw [hrr, hM] <;>
      ring

/-- **Transport of the infinitesimal rotation** by a matrix preserving the cross product. -/
theorem rotGen_lsub {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hc : ∀ a b : Fin 3 → ℝ, Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b)) (b : Fin 3 → ℝ) (F : Poly) :
    NullCone.rotGen b (lsub Q F) = lsub Q (NullCone.rotGen (Q *ᵥ b) F) := by
  apply MvPolynomial.funext
  intro x
  have h := hc b x
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  simp only [NullCone.rotGen, map_add, map_sub, map_mul, eval_C, eval_X, pderiv_lsub,
    eval_lsub, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
  linear_combination (eval (Q *ᵥ x) (pderiv 0 F)) * h0 + (eval (Q *ᵥ x) (pderiv 1 F)) * h1 +
    (eval (Q *ᵥ x) (pderiv 2 F)) * h2

end PlasmaLean.Fields.PoleJet
