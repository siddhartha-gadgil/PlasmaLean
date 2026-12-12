/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PoleJetLink
public import PlasmaLean.Theory.Fields.LeadingAxis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Linear substitutions and azimuthal modes of polynomials (note §13)

Part of Q-40 (N-219), step (E) of the assembly.

* `lsub Q F = F(Q x)`: linear substitution, with `eval_lsub`, the chain rule `pderiv_lsub`, the
  invariance of the Laplacian under orthogonal substitutions `laplacian_lsub`, and homogeneity.
* `modeP k F`: the azimuthal mode `k ∈ ℤ` of a complex polynomial about the `z`-axis, from the
  monomials of `F` in `(w, w̄, z) = (x + iy, x − iy, z)`. `sum_modeP`: `F = Σ_k modeP k F`;
  `rotOp_modeP`: `(x∂_y − y∂ₓ) modeP k F = i k modeP k F`; homogeneity and harmonicity pass to
  the modes; `lsub_rot_modeP`: a rotation by `θ` about the `z`-axis multiplies mode `k` by
  `e^{ikθ}`.
* `modes_unique`: polynomials of distinct modes are linearly independent (eigenvectors of
  `rotOp`).
-/

open MvPolynomial
open scoped Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

/-! ## Linear substitutions -/

section Subst

variable {R : Type*} [CommRing R]

/-- The linear substitution `F ↦ F(Q x)`. -/
def lsub (Q : Matrix (Fin 3) (Fin 3) R) : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval fun i => ∑ j, C (Q i j) * X j

theorem lsub_X (Q : Matrix (Fin 3) (Fin 3) R) (i : Fin 3) :
    lsub Q (X i) = ∑ j, C (Q i j) * X j := aeval_X _ _

theorem lsub_C (Q : Matrix (Fin 3) (Fin 3) R) (a : R) : lsub Q (C a) = C a := by
  simp [lsub]

theorem eval_lsub (Q : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) (F : MvPolynomial (Fin 3) R) :
    eval x (lsub Q F) = eval (Q.mulVec x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, lsub_X]
    simp [Matrix.mulVec, dotProduct, map_sum]

/-- **Chain rule** for a linear substitution. -/
theorem pderiv_lsub (Q : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) (F : MvPolynomial (Fin 3) R) :
    pderiv k (lsub Q F) = ∑ i, C (Q i k) * lsub Q (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, Derivation.leibniz, hp, lsub_X, smul_eq_mul, pderiv_X, Pi.single_apply,
      Fin.sum_univ_three]
    fin_cases n <;> fin_cases k <;> simp [lsub_X, Fin.sum_univ_three, pderiv_X] <;>
      ring

theorem map_lsub {S : Type*} [CommRing S] (φ : R →+* S) (Q : Matrix (Fin 3) (Fin 3) R)
    (F : MvPolynomial (Fin 3) R) : map φ (lsub Q F) = lsub (Q.map φ) (map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp [hp, lsub_X, map_sum]

theorem IsHomogeneous.lsub {F : MvPolynomial (Fin 3) R} {n : ℕ} (hF : F.IsHomogeneous n)
    (Q : Matrix (Fin 3) (Fin 3) R) : (lsub Q F).IsHomogeneous n := by
  have h := hF.aeval (fun i => ∑ j, C (Q i j) * X j) fun i =>
    IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_C_mul_X (Q i j) j)
  simpa [PlasmaLean.Fields.PoleJet.lsub] using h

/-- **The Laplacian commutes with orthogonal substitutions.** -/
theorem laplacian_lsub (Q : Matrix (Fin 3) (Fin 3) R) (hQ : Q * Q.transpose = 1)
    (F : MvPolynomial (Fin 3) R) :
    MvPolynomial.laplacian (lsub Q F) = lsub Q (MvPolynomial.laplacian F) := by
  have hO : ∀ i j : Fin 3, ∑ k, C (Q i k) * C (Q j k) =
      (if i = j then 1 else 0 : MvPolynomial (Fin 3) R) := fun i j => by
    have := congrArg (C : R → MvPolynomial (Fin 3) R) (congrFun (congrFun hQ i) j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, map_sum, map_mul,
      apply_ite C, map_one, map_zero] at this
    exact this
  have h00 := hO 0 0; have h01 := hO 0 1; have h02 := hO 0 2
  have h10 := hO 1 0; have h11 := hO 1 1; have h12 := hO 1 2
  have h20 := hO 2 0; have h21 := hO 2 1; have h22 := hO 2 2
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  simp only [laplacian_apply, pderiv_lsub, pderiv_C_mul, Fin.sum_univ_three, map_add]
  rw [pderiv_comm (1 : Fin 3) 0 F, pderiv_comm (2 : Fin 3) 0 F, pderiv_comm (2 : Fin 3) 1 F]
  linear_combination lsub Q (pderiv 0 (pderiv 0 F)) * h00 +
    lsub Q (pderiv 1 (pderiv 1 F)) * h11 + lsub Q (pderiv 2 (pderiv 2 F)) * h22 +
    2 * lsub Q (pderiv 0 (pderiv 1 F)) * h01 + 2 * lsub Q (pderiv 0 (pderiv 2 F)) * h02 +
    2 * lsub Q (pderiv 1 (pderiv 2 F)) * h12

theorem lsub_lsub (A B : Matrix (Fin 3) (Fin 3) R) (F : MvPolynomial (Fin 3) R) :
    lsub A (lsub B F) = lsub (B * A) F := by
  have h : (lsub A).comp (lsub B) = lsub (B * A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, lsub_X, map_add, map_mul, lsub_C, Fin.sum_univ_three,
      Matrix.mul_apply]
    ring
  exact congrArg (fun φ => φ F) h

end Subst

/-! ## Azimuthal modes -/

section Modes

open Complex

/-- The substitution `(X₀, X₁, X₂) ↦ (x + iy, x − iy, z)`. -/
def wMat : Matrix (Fin 3) (Fin 3) ℂ := !![1, I, 0; 1, -I, 0; 0, 0, 1]

/-- Its inverse. -/
def tMat : Matrix (Fin 3) (Fin 3) ℂ := !![1 / 2, 1 / 2, 0; -I / 2, I / 2, 0; 0, 0, 1]

theorem tMat_mul_wMat : tMat * wMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tMat, wMat, Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff] <;> norm_num

theorem lsub_w_t (F : CP) : lsub wMat (lsub tMat F) = F := by
  rw [lsub_lsub, tMat_mul_wMat]
  have h : lsub (1 : Matrix (Fin 3) (Fin 3) ℂ) = AlgHom.id ℂ CP := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [lsub_X, Matrix.one_apply]
  rw [h]; rfl

theorem lsub_w_X0 : lsub wMat (X 0) = X 0 + C I * X 1 := by
  simp [lsub_X, wMat, Fin.sum_univ_three]

theorem lsub_w_X1 : lsub wMat (X 1) = X 0 - C I * X 1 := by
  simp [lsub_X, wMat, Fin.sum_univ_three, sub_eq_add_neg]

theorem lsub_w_X2 : lsub wMat (X 2) = X 2 := by
  simp [lsub_X, wMat, Fin.sum_univ_three]

theorem lsub_w_monomial (m : Fin 3 →₀ ℕ) (c : ℂ) :
    lsub wMat (monomial m c) =
      C c * ((X 0 + C I * X 1) ^ m 0 * (X 0 - C I * X 1) ^ m 1 * X 2 ^ m 2) := by
  rw [monomial_eq, map_mul, lsub_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, lsub_w_X0, lsub_w_X1,
    lsub_w_X2]

theorem DM_lsub_monomial (m : Fin 3 →₀ ℕ) (c : ℂ) :
    DM ((m 0 + m 1 + m 2 : ℕ) : ℂ) (((m 0 : ℤ) - m 1 : ℤ) : ℂ) (lsub wMat (monomial m c)) := by
  rw [lsub_w_monomial]
  exact ((((DM_wp.pow (m 0)).mul (DM_wm.pow (m 1))).mul (DM_z.pow (m 2))).C_mul c).congr
    (by push_cast; ring) (by push_cast; ring)

/-- The azimuthal frequency `m₀ − m₁` of a monomial in `(w, w̄, z)`. -/
def mfreq (m : Fin 3 →₀ ℕ) : ℤ := (m 0 : ℤ) - m 1

/-- **The mode `k` part** of a complex polynomial about the `z`-axis. -/
def modeP (k : ℤ) (F : CP) : CP :=
  lsub wMat (∑ m ∈ (lsub tMat F).support with mfreq m = k, monomial m ((lsub tMat F).coeff m))

/-- The modes that occur. -/
def modeSet (F : CP) : Finset ℤ := (lsub tMat F).support.image mfreq

theorem sum_modeP (F : CP) : ∑ k ∈ modeSet F, modeP k F = F := by
  simp only [modeP, ← map_sum, modeSet]
  rw [Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem mfreq hm),
    ← as_sum, lsub_w_t]

theorem modeP_eq_zero {k : ℤ} {F : CP} (hk : k ∉ modeSet F) : modeP k F = 0 := by
  rw [modeP, Finset.sum_eq_zero, map_zero]
  intro m hm
  rw [Finset.mem_filter] at hm
  exact absurd (hm.2 ▸ Finset.mem_image_of_mem mfreq hm.1) hk

theorem rotOp_zero : rotOp 0 = 0 := by simp [rotOp]

theorem rotOp_sum {ι : Type*} (s : Finset ι) (f : ι → CP) :
    rotOp (∑ i ∈ s, f i) = ∑ i ∈ s, rotOp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rotOp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rotOp_add, ih]

/-- **Mode `k` is an eigenvector** of the rotation generator, with eigenvalue `i k`. -/
theorem rotOp_modeP (k : ℤ) (F : CP) : rotOp (modeP k F) = C (I * k) * modeP k F := by
  simp only [modeP, map_sum, rotOp_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [(DM_lsub_monomial m _).rot, ← (Finset.mem_filter.mp hm).2, mfreq]

theorem IsHomogeneous.modeP {F : CP} {n : ℕ} (hF : F.IsHomogeneous n) (k : ℤ) :
    (modeP k F).IsHomogeneous n := by
  refine IsHomogeneous.lsub (IsHomogeneous.sum _ _ n fun m hm => ?_) wMat
  have hm' := (Finset.mem_filter.mp hm).1
  refine isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_weight_one]
  exact (IsHomogeneous.lsub hF tMat) (mem_support_iff.mp hm')

/-- The rotation generator as a linear map. -/
def rotL : Module.End ℂ CP where
  toFun := rotOp
  map_add' := rotOp_add
  map_smul' c f := by simp [smul_eq_C_mul, rotOp_C_mul]

/-- **Distinct modes are independent.** -/
theorem modes_eq_zero {K : Finset ℤ} {v : ℤ → CP}
    (hv : ∀ k ∈ K, rotOp (v k) = C (I * k) * v k) (hs : ∑ k ∈ K, v k = 0) :
    ∀ k ∈ K, v k = 0 := by
  have hind : iSupIndep (rotL.eigenspace ∘ fun k : ℤ => I * k) :=
    rotL.eigenspaces_iSupIndep.comp fun a b h => by
      simpa [Complex.I_ne_zero] using h
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind K v (fun k hk => ?_) hs
  rw [Function.comp_apply, Module.End.mem_eigenspace_iff]
  change rotOp (v k) = (I * k) • v k
  rw [hv k hk, smul_eq_C_mul]

theorem rotOp_eq_rotGen (F : CP) : rotOp F = NullCone.rotGen ![0, 0, 1] F := by
  simp [rotOp, NullCone.rotGen]; ring

/-- **The modes of a harmonic polynomial are harmonic.** -/
theorem laplacian_modeP {F : CP} (hF : MvPolynomial.laplacian F = 0) (k : ℤ) :
    MvPolynomial.laplacian (modeP k F) = 0 := by
  by_cases hk : k ∈ modeSet F
  · refine modes_eq_zero (K := modeSet F) (v := fun k => MvPolynomial.laplacian (modeP k F))
      (fun k _ => ?_) ?_ k hk
    · rw [rotOp_eq_rotGen, ← NullCone.laplacian_rotGen, ← rotOp_eq_rotGen, rotOp_modeP,
        ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    · rw [← map_sum, sum_modeP, hF]
  · rw [modeP_eq_zero hk, map_zero]

/-! ## Rotations about the `z`-axis -/

/-- The rotation by `θ` about the `z`-axis. -/
def rzR (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- The same rotation, complexified. -/
def rzC (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (rzR θ).map ((↑) : ℝ → ℂ)

/-- `e^{iθ}`. -/
def ez (θ : ℝ) : ℂ := exp (θ * I)

theorem ez_ne (θ : ℝ) : ez θ ≠ 0 := exp_ne_zero _

/-- The rotation in `(w, w̄, z)`: `diag(e^{iθ}, e^{−iθ}, 1)`. -/
def dMat (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![ez θ, 0, 0; 0, ez (-θ), 0; 0, 0, 1]

theorem ez_neg (θ : ℝ) : ez (-θ) = (ez θ)⁻¹ := by
  rw [ez, ez, ← exp_neg, ofReal_neg, neg_mul]

theorem ez_eq (θ : ℝ) : ez θ = Real.cos θ + Real.sin θ * I := by
  rw [ez, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

theorem ez_neg_eq (θ : ℝ) : ez (-θ) = Real.cos θ - Real.sin θ * I := by
  rw [ez_eq, Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

theorem wMat_mul_rzC (θ : ℝ) : wMat * rzC θ = dMat θ * wMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wMat, rzC, rzR, dMat, Matrix.mul_apply, Fin.sum_univ_three, ez_eq, Complex.ext_iff]

theorem lsub_dMat_monomial (θ : ℝ) (m : Fin 3 →₀ ℕ) (c : ℂ) :
    lsub (dMat θ) (monomial m c) = C (ez θ ^ mfreq m) * monomial m c := by
  have h0 : lsub (dMat θ) (X 0) = C (ez θ) * X 0 := by simp [lsub_X, dMat, Fin.sum_univ_three]
  have h1 : lsub (dMat θ) (X 1) = C (ez (-θ)) * X 1 := by
    simp [lsub_X, dMat, Fin.sum_univ_three]
  have h2 : lsub (dMat θ) (X 2) = X 2 := by simp [lsub_X, dMat, Fin.sum_univ_three]
  have hs : ez θ ^ mfreq m = ez θ ^ (m 0) * ez (-θ) ^ (m 1) := by
    rw [mfreq, zpow_sub₀ (ez_ne θ), zpow_natCast, zpow_natCast, ez_neg, div_eq_mul_inv, inv_pow]
  rw [monomial_eq, map_mul, lsub_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h1, h2, hs, map_mul,
    map_pow, map_pow]
  ring

/-- **A rotation by `θ` about the `z`-axis multiplies mode `k` by `e^{ikθ}`.** -/
theorem lsub_rzC_modeP (θ : ℝ) (k : ℤ) (F : CP) :
    lsub (rzC θ) (modeP k F) = C (ez θ ^ k) * modeP k F := by
  rw [modeP, lsub_lsub, wMat_mul_rzC, ← lsub_lsub]
  have hM : lsub (dMat θ) (∑ m ∈ (lsub tMat F).support with mfreq m = k,
      monomial m ((lsub tMat F).coeff m)) = C (ez θ ^ k) * ∑ m ∈ (lsub tMat F).support with
        mfreq m = k, monomial m ((lsub tMat F).coeff m) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [lsub_dMat_monomial, (Finset.mem_filter.mp hm).2]
  rw [hM, map_mul, lsub_C]

/-! ## Real polynomials -/

theorem rotOp_map_conj (f : CP) :
    rotOp (map (starRingEnd ℂ) f) = map (starRingEnd ℂ) (rotOp f) := by
  simp [rotOp, pderiv_map]

theorem modeP_subset {K : Finset ℤ} {F : CP} (hK : modeSet F ⊆ K) :
    ∑ k ∈ K, modeP k F = F := by
  rw [← Finset.sum_subset hK fun k _ hk => modeP_eq_zero hk, sum_modeP]

/-- **Modes of a real polynomial come in conjugate pairs.** -/
theorem modeP_neg_real (G : MvPolynomial (Fin 3) ℝ) (k : ℤ) :
    modeP (-k) (map Complex.ofRealHom G) =
      map (starRingEnd ℂ) (modeP k (map Complex.ofRealHom G)) := by
  set F := map Complex.ofRealHom G
  have hF : map (starRingEnd ℂ) F = F := by
    simp only [F, MvPolynomial.map_map]
    rw [show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom from
      RingHom.ext fun x => Complex.conj_ofReal x]
  classical
  set K : Finset ℤ := modeSet F ∪ (modeSet F).image (fun k => -k)
  have hKneg : ∀ k ∈ K, -k ∈ K := fun k hk => by
    rcases Finset.mem_union.mp hk with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [neg_neg]; exact Finset.mem_union_left _ ha
  have hsum2 : ∑ k ∈ K, map (starRingEnd ℂ) (modeP (-k) F) = F := by
    have h : ∑ k ∈ K, modeP (-k) F = ∑ k ∈ K, modeP k F :=
      Finset.sum_nbij' (fun k => -k) (fun k => -k) hKneg hKneg (fun k _ => neg_neg k)
        (fun k _ => neg_neg k) (fun k _ => rfl)
    rw [← map_sum, h, modeP_subset Finset.subset_union_left, hF]
  have hv := modes_eq_zero (K := K)
    (v := fun k => modeP k F - map (starRingEnd ℂ) (modeP (-k) F)) (fun k _ => by
      rw [rotOp_sub, rotOp_map_conj, rotOp_modeP, rotOp_modeP]
      simp only [map_mul, map_C, conj_I, map_neg, map_intCast, Int.cast_neg]
      ring) (by rw [Finset.sum_sub_distrib, modeP_subset Finset.subset_union_left, hsum2,
        sub_self])
  by_cases hk : -k ∈ K
  · have := hv (-k) hk
    simp only [neg_neg] at this
    exact sub_eq_zero.mp this
  · have h1 : -k ∉ modeSet F := fun h => hk (Finset.mem_union_left _ h)
    have h2 : k ∉ modeSet F := fun h => hk (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
    rw [modeP_eq_zero h1, modeP_eq_zero h2, map_zero]

end Modes

end PlasmaLean.Fields.PoleJet
