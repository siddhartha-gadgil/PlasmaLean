/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.PolyModes
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Only the translation mode survives (note §13–15, assembly)

Part of Q-40 (N-219), step (E) of the assembly.

* `PoleTest`: the statement of `PoleJet.pole_eq_zero` (proved on demand in `PoleJetCore`); the
  results here take it as a hypothesis, so that this module stays in the default build.
* `snd_detV_add`, `snd_detV_smul`: the `τ`-linear part of the symbolic rank numerator is linear
  in the direction (by a two-parameter family `V₀ + a V₁ + b V₂`).
* `Lam L j H₀ h`: the linearized rank numerator at `S^j V₀(H₀)` in the direction `V₁(h)`; it is
  linear in `h`.
* `fourier_zero`: `Σ_k (e^{ikθ} − 1) c_k = 0` for all `θ` forces `c_k = 0` for `k ≠ 0`.
* `lam_modes`: **only frequency `±1` at order `j = 1` survives.** If the linearized rank numerator
  is invariant under rotations about the axis of an axisymmetric leading harmonic `G₀` of degree
  `L ≥ 1`, then every nonzero azimuthal mode `k ≠ 0` of the harmonic `G` of degree `L + j` has
  `j = 1` and `k = ±1`.
-/

open MvPolynomial
open scoped Polynomial

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Fields.NullCone (hgradR detV)

/-- The pole test `PoleJet.pole_eq_zero`, as a proposition. -/
def PoleTest : Prop :=
  ∀ L j k : ℤ, 1 ≤ L → 1 ≤ j → 1 ≤ k → (pole (ringOps ℤ) ⟨6, L, j, k⟩).1 = 0 →
    (pole (ringOps ℤ) ⟨6, L, j, k⟩).2 = 0 → j = 1 ∧ k = 1

/-- `PoleJet.modes_eq_one`, with the pole test as a hypothesis. -/
theorem modes_eq_one_of {L j k : ℕ} (hP : PoleTest) (hL : 1 ≤ L) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {H0 h : CP} (hH : H0.IsHomogeneous L) (rH : rotOp H0 = 0)
    (lH : MvPolynomial.laplacian H0 = 0) (nH : H0 ≠ 0) (hh : h.IsHomogeneous (L + j))
    (rh : rotOp h = C (Complex.I * k) * h) (lh : MvPolynomial.laplacian h = 0) (nh : h ≠ 0)
    (h0 : snd (detV (2 * (L + j) + 3)
      (VsymC (fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) H0 i)
        (hgradR (2 * (L + j) + 1) h))) = 0) :
    j = 1 ∧ k = 1 := by
  obtain ⟨p1, p2⟩ := pole_zero_of_snd hH rH lH nH hh rh lh nh h0
  have := hP L j k (by exact_mod_cast hL) (by exact_mod_cast hj) (by exact_mod_cast hk) p1 p2
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-! ## Linearity in the direction -/

section Lin

/-- Coefficients `ℂ[a, b]`. -/
abbrev AB := MvPolynomial (Fin 2) ℂ

/-- `(a, b) ↦ (s τ, t τ)`. -/
def psi (s t : ℂ) : AB →+* ℂ[X] :=
  (MvPolynomial.aeval ![Polynomial.C s * Polynomial.X, Polynomial.C t * Polynomial.X]).toRingHom

theorem psi_C (s t a : ℂ) : psi s t (C a) = Polynomial.C a := by simp [psi]

theorem psi_X (s t : ℂ) (i : Fin 2) :
    psi s t (X i) = Polynomial.C (![s, t] i) * Polynomial.X := by
  fin_cases i <;> simp [psi]

theorem coeff0_psi (s t : ℂ) (c : AB) : (psi s t c).coeff 0 = c.coeff 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [psi_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    rw [map_mul, psi_X, ← mul_assoc, Polynomial.coeff_mul_X_zero, MvPolynomial.coeff_mul_X']
    simp

theorem coeff1_psi (s t : ℂ) (c : AB) :
    (psi s t c).coeff 1 = s * c.coeff (Finsupp.single 0 1) + t * c.coeff (Finsupp.single 1 1) := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    have h1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    rw [psi_C, Polynomial.coeff_C, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    simp [h0, h1]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]; simp; ring
  | mul_X p i _ =>
    rw [map_mul, psi_X, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      coeff0_psi, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
    fin_cases i <;> simp <;> ring

/-- The two-parameter family `V₀ + a V₁ + b V₂`. -/
def VAB (W0 W1 W2 : Fin 3 → CP) : Fin 3 → MvPolynomial (Fin 3) AB := fun i =>
  map C (W0 i) + C (X 0) * map C (W1 i) + C (X 1) * map C (W2 i)

theorem psi_comp_C (s t : ℂ) : (psi s t).comp (C : ℂ →+* AB) = Polynomial.C :=
  RingHom.ext fun a => psi_C s t a

theorem map_psi_VAB (s t : ℂ) (W0 W1 W2 : Fin 3 → CP) :
    (fun i => map (psi s t) (VAB W0 W1 W2 i)) = VsymC W0 fun i => C s * W1 i + C t * W2 i := by
  funext i
  simp only [VAB, VsymC, map_add, map_mul, MvPolynomial.map_map, psi_comp_C, map_C, psi_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem coeff_snd_detV_lin (e : ℕ) (W0 W1 W2 : Fin 3 → CP) (s t : ℂ) (m : Fin 3 →₀ ℕ) :
    (snd (detV e (VsymC W0 fun i => C s * W1 i + C t * W2 i))).coeff m =
      s * ((detV e (VAB W0 W1 W2)).coeff m).coeff (Finsupp.single 0 1) +
        t * ((detV e (VAB W0 W1 W2)).coeff m).coeff (Finsupp.single 1 1) := by
  rw [← map_psi_VAB, ← NullCone.map_detV, coeff_snd, MvPolynomial.coeff_map, coeff1_psi]

theorem VsymC_one_zero (W0 W1 W2 : Fin 3 → CP) :
    (VsymC W0 fun i => C 1 * W1 i + C 0 * W2 i) = VsymC W0 W1 := by
  simp

theorem VsymC_zero_one (W0 W1 W2 : Fin 3 → CP) :
    (VsymC W0 fun i => C 0 * W1 i + C 1 * W2 i) = VsymC W0 W2 := by
  simp

/-- **Additivity in the direction.** -/
theorem snd_detV_add (e : ℕ) (W0 W1 W2 : Fin 3 → CP) :
    snd (detV e (VsymC W0 (W1 + W2))) =
      snd (detV e (VsymC W0 W1)) + snd (detV e (VsymC W0 W2)) := by
  ext m
  have h11 := coeff_snd_detV_lin e W0 W1 W2 1 1 m
  have h10 := coeff_snd_detV_lin e W0 W1 W2 1 0 m
  have h01 := coeff_snd_detV_lin e W0 W1 W2 0 1 m
  rw [VsymC_one_zero] at h10
  rw [VsymC_zero_one] at h01
  simp only [map_one, one_mul] at h11
  rw [show W1 + W2 = fun i => W1 i + W2 i from rfl, h11,
    show (snd (detV e (VsymC W0 W1)) + snd (detV e (VsymC W0 W2))).coeff m =
      (snd (detV e (VsymC W0 W1))).coeff m + (snd (detV e (VsymC W0 W2))).coeff m from by simp,
    h10, h01]
  ring

/-- **Homogeneity in the direction.** -/
theorem snd_detV_smul (e : ℕ) (W0 W1 : Fin 3 → CP) (c : ℂ) :
    snd (detV e (VsymC W0 fun i => C c * W1 i)) = C c * snd (detV e (VsymC W0 W1)) := by
  ext m
  have hc := coeff_snd_detV_lin e W0 W1 0 c 0 m
  have h1 := coeff_snd_detV_lin e W0 W1 0 1 0 m
  rw [VsymC_one_zero] at h1
  simp only [Pi.zero_apply, mul_zero, add_zero] at hc
  rw [coeff_C_mul, hc, h1]
  ring

/-- The linearized rank numerator at `S^j V₀(H₀)` in the direction `V₁(h)`. -/
def Lam (L j : ℕ) (H0 h : CP) : CP :=
  snd (detV (2 * (L + j) + 3)
    (VsymC (fun i => normSq (Fin 3) ℂ ^ j * hgradR (2 * L + 1) H0 i) (hgradR (2 * (L + j) + 1) h)))

theorem hgradR_add' (e : ℕ) (f g : CP) : hgradR e (f + g) = hgradR e f + hgradR e g := by
  funext i
  simp [NullCone.hgradR, NullCone.gradR]
  ring

theorem hgradR_C_mul' (e : ℕ) (c : ℂ) (f : CP) :
    hgradR e (C c * f) = fun i => C c * hgradR e f i := by
  funext i
  simp [NullCone.hgradR, NullCone.gradR]
  ring

theorem Lam_add (L j : ℕ) (H0 f g : CP) : Lam L j H0 (f + g) = Lam L j H0 f + Lam L j H0 g := by
  rw [Lam, hgradR_add', snd_detV_add]; rfl

theorem Lam_C_mul (L j : ℕ) (H0 : CP) (c : ℂ) (f : CP) :
    Lam L j H0 (C c * f) = C c * Lam L j H0 f := by
  rw [Lam, hgradR_C_mul', snd_detV_smul]; rfl

theorem Lam_zero (L j : ℕ) (H0 : CP) : Lam L j H0 0 = 0 := by
  have := Lam_C_mul L j H0 0 0
  simpa using this

theorem Lam_sum (L j : ℕ) (H0 : CP) {ι : Type*} (s : Finset ι) (f : ι → CP) :
    Lam L j H0 (∑ i ∈ s, f i) = ∑ i ∈ s, Lam L j H0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lam_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lam_add, ih]

end Lin

/-! ## Fourier independence -/

section Fourier

open Complex

theorem ez_injOn : Set.InjOn ez (Set.Ioc (-Real.pi) Real.pi) := by
  intro a ha b hb h
  have h1 := Complex.arg_cos_add_sin_mul_I ⟨ha.1, ha.2⟩
  have h2 := Complex.arg_cos_add_sin_mul_I ⟨hb.1, hb.2⟩
  rw [← ofReal_cos, ← ofReal_sin, ← ez_eq] at h1
  rw [← ofReal_cos, ← ofReal_sin, ← ez_eq, ← h] at h2
  exact h1.symm.trans h2

theorem range_ez_infinite : (Set.range ez).Infinite := by
  exact ((Set.Ioc_infinite (by linarith [Real.pi_pos] : -Real.pi < Real.pi)).image
    ez_injOn).mono (Set.image_subset_range _ _)

/-- **Fourier independence.** If `Σ_k (e^{ikθ} − 1) c_k = 0` for every `θ`, then `c_k = 0` for every
`k ≠ 0`. -/
theorem fourier_zero {K : Finset ℤ} (c : ℤ → ℂ)
    (h : ∀ θ : ℝ, ∑ k ∈ K, (ez θ ^ k - 1) * c k = 0) : ∀ k ∈ K, k ≠ 0 → c k = 0 := by
  classical
  set N : ℕ := ∑ k ∈ K, k.natAbs
  have hN : ∀ k ∈ K, 0 ≤ k + N := fun k hk => by
    have : k.natAbs ≤ N :=
      Finset.single_le_sum (f := fun k => k.natAbs) (fun _ _ => Nat.zero_le _) hk
    omega
  set P : ℂ[X] := ∑ k ∈ K, (Polynomial.monomial (k + N).toNat (c k) - Polynomial.monomial N (c k))
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (range_ez_infinite.mono ?_)
    rintro _ ⟨θ, rfl⟩
    have hθ := h θ
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, P, Polynomial.eval_finsetSum,
      Polynomial.eval_sub, Polynomial.eval_monomial]
    have e : ∀ k ∈ K, c k * ez θ ^ (k + N).toNat - c k * ez θ ^ N =
        ez θ ^ N * ((ez θ ^ k - 1) * c k) := fun k hk => by
      have h1 : (ez θ ^ (k + N).toNat : ℂ) = ez θ ^ k * ez θ ^ N := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (hN k hk), zpow_add₀ (ez_ne θ), zpow_natCast]
      rw [h1]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hθ, mul_zero]
  intro k hk hk0
  have hc := congrArg (fun p : ℂ[X] => p.coeff (k + N).toNat) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single k] at hc
  · have hne : N ≠ (k + N).toNat := by have := hN k hk; omega
    simpa [hne] using hc
  · intro b hb hbk
    have h1 : (b + N).toNat ≠ (k + N).toNat := by have := hN b hb; have := hN k hk; omega
    have h2 : N ≠ (k + N).toNat := by have := hN k hk; omega
    simp [h1, h2]
  · intro hk'; exact absurd hk hk'

end Fourier

/-! ## The surviving modes -/

section Survive

open Complex

theorem laplacian_map_ofReal (G : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.laplacian (map ofRealHom G) = map ofRealHom (MvPolynomial.laplacian G) := by
  simp [laplacian_apply, pderiv_map]

theorem map_conj_eq_zero {f : CP} (h : map (starRingEnd ℂ) f = 0) : f = 0 :=
  map_injective _ (RingHom.injective _) (by rw [h, map_zero])

/-- The rotated polynomial as a sum over modes. -/
theorem lsub_rzC_eq_sum (θ : ℝ) (F : CP) :
    lsub (rzC θ) F = ∑ k ∈ modeSet F, C (ez θ ^ k) * modeP k F := by
  conv_lhs => rw [← sum_modeP F]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => lsub_rzC_modeP θ k F

/-- **Rotation invariance of the linearized numerator kills every mode `k ≠ 0`.** -/
theorem lam_modeP_eq_zero {L j : ℕ} {H0 F : CP}
    (hrot : ∀ θ : ℝ, Lam L j H0 (lsub (rzC θ) F) = Lam L j H0 F) {k : ℤ} (hk : k ∈ modeSet F)
    (hk0 : k ≠ 0) : Lam L j H0 (modeP k F) = 0 := by
  ext m
  rw [show (0 : CP).coeff m = 0 from by simp]
  refine fourier_zero (K := modeSet F) (fun k => (Lam L j H0 (modeP k F)).coeff m)
    (fun θ => ?_) k hk hk0
  have h1 := hrot θ
  rw [lsub_rzC_eq_sum, Lam_sum] at h1
  conv_rhs at h1 => rw [← sum_modeP F]
  rw [Lam_sum] at h1
  have h2 := congrArg (fun p : CP => p.coeff m) h1
  simp only [Lam_C_mul, MvPolynomial.coeff_sum, coeff_C_mul] at h2
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Only frequency `±1` at order one survives** (note §14–15). -/
theorem lam_modes (hP : PoleTest) {L j : ℕ} (hL : 1 ≤ L) (hj : 1 ≤ j) {H0 : CP}
    {G : MvPolynomial (Fin 3) ℝ} (hH : H0.IsHomogeneous L) (rH : rotOp H0 = 0)
    (lH : MvPolynomial.laplacian H0 = 0) (nH : H0 ≠ 0) (hG : G.IsHomogeneous (L + j))
    (lG : MvPolynomial.laplacian G = 0)
    (hrot : ∀ θ : ℝ, Lam L j H0 (lsub (rzC θ) (map ofRealHom G)) = Lam L j H0 (map ofRealHom G))
    {k : ℤ} (hk0 : k ≠ 0) (hne : modeP k (map ofRealHom G) ≠ 0) : j = 1 ∧ (k = 1 ∨ k = -1) := by
  set F := map ofRealHom G with hFdef
  have hFh : F.IsHomogeneous (L + j) := hG.map _
  have hFl : MvPolynomial.laplacian F = 0 := by rw [laplacian_map_ofReal, lG, map_zero]
  have hmem : ∀ k, modeP k F ≠ 0 → k ∈ modeSet F := fun k h => by
    by_contra hk; exact h (modeP_eq_zero hk)
  have key : ∀ n : ℕ, 1 ≤ n → modeP n F ≠ 0 → j = 1 ∧ n = 1 := fun n hn hne' => by
    refine modes_eq_one_of hP hL hj hn hH rH lH nH (IsHomogeneous.modeP hFh n) ?_
      (laplacian_modeP hFl n) hne'
      (lam_modeP_eq_zero hrot (hmem _ hne') (by exact_mod_cast (by omega : n ≠ 0)))
    rw [rotOp_modeP]; push_cast; rfl
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = n := ⟨(-k).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hne' : modeP n F ≠ 0 := by
      rw [← hn, hFdef, modeP_neg_real]
      exact fun h => hne (map_conj_eq_zero h)
    obtain ⟨h1, h2⟩ := key n (by omega) hne'
    exact ⟨h1, Or.inr (by omega)⟩
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    subst hn
    obtain ⟨h1, h2⟩ := key n (by omega) hne
    exact ⟨h1, Or.inl (by omega)⟩

end Survive

/-! ## The translation mode -/

section Trans

open Complex

/-- `T₊ = S ∂₊H − (2L+1) w H`, the mode `+1` part of a transverse derivative of
`H S^{−(2L+1)/2}`. -/
def Tp (L : ℕ) (H : CP) : CP :=
  normSq (Fin 3) ℂ * dP H - C (2 * (L : ℂ) + 1) * ((X 0 + C I * X 1) * H)

/-- `T₋ = S ∂₋H − (2L+1) w̄ H`, mode `−1`. -/
def Tm (L : ℕ) (H : CP) : CP :=
  normSq (Fin 3) ℂ * dM H - C (2 * (L : ℂ) + 1) * ((X 0 - C I * X 1) * H)

theorem DM_Tp {L : ℕ} {H : CP} (hH : DM L 0 H) : DM ((L : ℂ) + 1) 1 (Tp L H) :=
  ((DM_normSq.mul hH.dP).congr (by ring) (by ring)).sub
    (((DM_wp.mul hH).C_mul (2 * (L : ℂ) + 1)).congr (by ring) (by ring))

theorem isHomogeneous_Tp {L : ℕ} (hL : 1 ≤ L) {H : CP} (hH : H.IsHomogeneous L) :
    (Tp L H).IsHomogeneous (L + 1) := by
  have hd : (dP H).IsHomogeneous (L - 1) :=
    (hH.pderiv (i := 0)).add ((hH.pderiv (i := 1)).C_mul _)
  have hw : (X 0 + C I * X 1 : CP).IsHomogeneous 1 :=
    (isHomogeneous_X ℂ 0).add ((isHomogeneous_X ℂ 1).C_mul _)
  have h1 := (isHomogeneous_normSq (σ := Fin 3) (R := ℂ)).mul hd
  have h2 := (hw.mul hH).C_mul (2 * (L : ℂ) + 1)
  rw [show 2 + (L - 1) = L + 1 by omega] at h1
  rw [show 1 + L = L + 1 by omega] at h2
  exact h1.sub h2

theorem pderiv_normSq' (i : Fin 3) : pderiv i (normSq (Fin 3) ℂ) = 2 * X i := by
  fin_cases i <;> simp [normSq_def, Fin.sum_univ_three, pderiv_X]

theorem lap_normSq_mul' (q : CP) : MvPolynomial.laplacian (normSq (Fin 3) ℂ * q) =
    normSq (Fin 3) ℂ * MvPolynomial.laplacian q + 6 * q + 4 * eulerOp q := by
  rw [laplacian_mul, laplacian_normSq]
  simp only [pderiv_normSq', eulerOp, Fin.sum_univ_three, Fintype.card_fin]
  push_cast
  ring

theorem lap_wp_mul (q : CP) : MvPolynomial.laplacian ((X 0 + C I * X 1) * q) =
    2 * dP q + (X 0 + C I * X 1) * MvPolynomial.laplacian q := by
  have h0 : MvPolynomial.laplacian (X 0 + C I * X 1 : CP) = 0 := by
    rw [map_add, ← smul_eq_C_mul, map_smul, laplacian_X, laplacian_X, smul_zero, add_zero]
  rw [laplacian_mul, h0, zero_mul, zero_add]
  simp only [Fin.sum_univ_three, map_add, pderiv_X, pderiv_C_mul, dP]
  simp only [Fin.isValue, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, add_zero, zero_add, mul_one, zero_mul]
  ring

theorem lap_dP (q : CP) : MvPolynomial.laplacian (dP q) = dP (MvPolynomial.laplacian q) := by
  rw [dP, map_add, ← smul_eq_C_mul, map_smul, NullCone.laplacian_pderiv, NullCone.laplacian_pderiv,
    dP, smul_eq_C_mul]

theorem lap_Tp {L : ℕ} {H : CP} (hH : DM L 0 H) (lH : MvPolynomial.laplacian H = 0) :
    MvPolynomial.laplacian (Tp L H) = 0 := by
  rw [Tp, map_sub, lap_normSq_mul', ← smul_eq_C_mul, map_smul, lap_wp_mul, lap_dP, lH,
    hH.dP.euler, smul_eq_C_mul]
  simp only [dP, map_zero, mul_zero, zero_add, add_zero, map_add, map_sub, map_mul, map_natCast,
    map_one, map_ofNat]
  ring

theorem J_Tp_coeff0 {L : ℕ} {H : CP} (hH : DM L 0 H) (lH : MvPolynomial.laplacian H = 0) :
    (J (Tp L H)).coeff 0 = -(((L : ℂ) + 1) * (L + 2) / 2) * (J H).coeff 0 := by
  have hr := harm_rec hH lH 0
  have e : J (Tp L H) = (1 + Polynomial.X) * (2 * Polynomial.derivative (J H)) -
      Polynomial.C (2 * (L : ℂ) + 1) * J H := by
    have e1 : J (Tp L H) = J (normSq (Fin 3) ℂ) * J (dP H) -
        Polynomial.C (2 * (L : ℂ) + 1) * (J (X 0 + C I * X 1) * J H) := by
      simp only [Tp, map_sub, map_mul]; simp
    rw [e1, J_normSq, J_dP, J_wp, one_mul]
  rw [e]
  simp [Polynomial.coeff_derivative, Polynomial.mul_coeff_zero] at hr ⊢
  linear_combination (1 / 2 : ℂ) * hr

/-- A harmonic mode polynomial with vanishing first jet coefficient is zero. -/
theorem eq_zero_of_J_coeff0 {n μ : ℕ} {h : CP} (hh : h.IsHomogeneous n)
    (hr : rotOp h = C (I * μ) * h) (hl : MvPolynomial.laplacian h = 0) (h0 : (J h).coeff 0 = 0) :
    h = 0 := by
  have dm := DM.of_hom hh hr
  have hc : ∀ m, (J h).coeff m = 0 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      have := harm_rec dm hl m
      rw [ih, mul_zero] at this
      have hne : 4 * ((m : ℂ) + 1) * ((μ : ℂ) + m + 1) ≠ 0 := by
        have : (4 * (m + 1) * (μ + m + 1) : ℕ) ≠ 0 := by positivity
        exact_mod_cast this
      exact (mul_eq_zero.mp this).resolve_left hne
  exact eq_zero_of_J n h μ hh hr (by ext m; rw [hc m, Polynomial.coeff_zero])

/-- **The harmonic polynomials of mode `+1` and degree `L + 1` are the multiples of `T₊`.** -/
theorem mode1_eq {L : ℕ} (hL : 1 ≤ L) {H h : CP} (hH : H.IsHomogeneous L) (rH : rotOp H = 0)
    (lH : MvPolynomial.laplacian H = 0) (nH : H ≠ 0) (hh : h.IsHomogeneous (L + 1))
    (rh : rotOp h = C I * h) (lh : MvPolynomial.laplacian h = 0) :
    h = C ((J h).coeff 0 / (J (Tp L H)).coeff 0) * Tp L H := by
  have dH : DM L 0 H := DM.of_hom hH (by rw [rH]; simp)
  have hT0 : (J (Tp L H)).coeff 0 ≠ 0 := by
    rw [J_Tp_coeff0 dH lH]
    refine mul_ne_zero (by
      have : ((L : ℂ) + 1) * (L + 2) ≠ 0 := by
        have : ((L + 1) * (L + 2) : ℕ) ≠ 0 := by positivity
        exact_mod_cast this
      simpa using this) fun h0 => nH ?_
    exact eq_zero_of_J_coeff0 (μ := 0) hH (by rw [rH]; simp) lH h0
  rw [← sub_eq_zero]
  refine eq_zero_of_J_coeff0 (n := L + 1) (μ := 1)
    (hh.sub ((isHomogeneous_Tp hL hH).C_mul _)) ?_ ?_ ?_
  · rw [rotOp_sub, rotOp_C_mul, rh, (DM_Tp dH).rot]; simp only [Nat.cast_one, mul_one]; ring
  · rw [map_sub, ← smul_eq_C_mul, map_smul, lap_Tp dH lH, lh, smul_zero, sub_zero]
  · rw [show J (h - C ((J h).coeff 0 / (J (Tp L H)).coeff 0) * Tp L H) =
        J h - J (C ((J h).coeff 0 / (J (Tp L H)).coeff 0) * Tp L H) from map_sub _ _ _, J_C,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    field_simp
    ring

theorem map_conj_Tp {L : ℕ} {H : CP} (hH : map (starRingEnd ℂ) H = H) :
    map (starRingEnd ℂ) (Tp L H) = Tm L H := by
  simp only [Tp, Tm, dP, dM, map_sub, map_mul, map_add, map_C, ← pderiv_map, hH, map_X,
    conj_I, map_ofNat, map_natCast, map_one, map_neg]
  simp [normSq_def, Fin.sum_univ_three]
  ring

/-- The translation polynomial `S (c · ∇H) − (2L+1)(c · x) H`, the numerator of
`c · ∇(H S^{−(2L+1)/2})`. -/
def transR (L : ℕ) (c : Fin 3 → ℝ) (H : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  normSq (Fin 3) ℝ * (∑ i, C (c i) * pderiv i H) -
    C (2 * (L : ℝ) + 1) * ((∑ i, C (c i) * X i) * H)

theorem map_transR (L : ℕ) (c : Fin 3 → ℝ) (hc : c 2 = 0) (H : MvPolynomial (Fin 3) ℝ) :
    map ofRealHom (transR L c H) =
      C ((c 0 - I * c 1) / 2) * Tp L (map ofRealHom H) +
        C ((c 0 + I * c 1) / 2) * Tm L (map ofRealHom H) := by
  apply MvPolynomial.funext
  intro x
  simp only [transR, Tp, Tm, dP, dM, map_sub, map_mul, map_add, map_C, pderiv_map,
    eval_C, eval_X, map_X, Fin.sum_univ_three, hc]
  simp [normSq_def, Fin.sum_univ_three]
  ring_nf
  simp only [I_sq]
  ring

end Trans

/-! ## Conclusions -/

section Conclude

open Complex

theorem lsub_real_of {θ : ℝ} {G : MvPolynomial (Fin 3) ℝ}
    (h : lsub (rzC θ) (map ofRealHom G) = map ofRealHom G) : lsub (rzR θ) G = G :=
  map_injective ofRealHom ofReal_injective (by rw [map_lsub]; exact h)

theorem map_conj_real (G : MvPolynomial (Fin 3) ℝ) :
    map (starRingEnd ℂ) (map ofRealHom G) = map ofRealHom G := by
  rw [MvPolynomial.map_map, show (starRingEnd ℂ).comp ofRealHom = ofRealHom from
    RingHom.ext fun x => conj_ofReal x]

theorem sum_modeP_of {F : CP} {K0 : Finset ℤ} (h : ∀ k, k ∉ K0 → modeP k F = 0) :
    ∑ k ∈ K0, modeP k F = F := by
  classical
  conv_rhs => rw [← modeP_subset (K := modeSet F ∪ K0) Finset.subset_union_left]
  refine (Finset.sum_subset Finset.subset_union_right fun k _ hk => h k hk)

/-- **At an order `j ≥ 2`, the harmonic is axisymmetric** (note §13–14). -/
theorem invariant_of_lam (hP : PoleTest) {L j : ℕ} (hL : 1 ≤ L) (hj : 2 ≤ j)
    {G0 G : MvPolynomial (Fin 3) ℝ} (hG0 : G0.IsHomogeneous L) (rG0 : rotOp (map ofRealHom G0) = 0)
    (lG0 : MvPolynomial.laplacian G0 = 0) (nG0 : G0 ≠ 0) (hG : G.IsHomogeneous (L + j))
    (lG : MvPolynomial.laplacian G = 0)
    (hrot : ∀ θ : ℝ, Lam L j (map ofRealHom G0) (lsub (rzC θ) (map ofRealHom G)) =
      Lam L j (map ofRealHom G0) (map ofRealHom G)) (θ : ℝ) :
    lsub (rzR θ) G = G := by
  have hH := hG0.map ofRealHom
  have lH : MvPolynomial.laplacian (map ofRealHom G0) = 0 := by
    rw [laplacian_map_ofReal, lG0, map_zero]
  have nH : map ofRealHom G0 ≠ 0 := fun h => nG0 (map_injective ofRealHom ofReal_injective
    (by rw [h, map_zero]))
  have hz : ∀ k, k ∉ ({0} : Finset ℤ) → modeP k (map ofRealHom G) = 0 := fun k hk => by
    by_contra hne
    have := (lam_modes hP (by omega) (by omega) hH rG0 lH nH hG lG hrot
      (by simpa using hk) hne).1
    omega
  refine lsub_real_of ?_
  conv_lhs => rw [← sum_modeP_of hz]
  conv_rhs => rw [← sum_modeP_of hz]
  simp [lsub_rzC_modeP]

/-- **At order one, the non-axisymmetric part is a translation** (note §15): adding the
translation polynomial of a transverse vector `c` makes the harmonic axisymmetric. -/
theorem correction_of_lam (hP : PoleTest) {L : ℕ} (hL : 1 ≤ L)
    {G0 G : MvPolynomial (Fin 3) ℝ} (hG0 : G0.IsHomogeneous L) (rG0 : rotOp (map ofRealHom G0) = 0)
    (lG0 : MvPolynomial.laplacian G0 = 0) (nG0 : G0 ≠ 0) (hG : G.IsHomogeneous (L + 1))
    (lG : MvPolynomial.laplacian G = 0)
    (hrot : ∀ θ : ℝ, Lam L 1 (map ofRealHom G0) (lsub (rzC θ) (map ofRealHom G)) =
      Lam L 1 (map ofRealHom G0) (map ofRealHom G)) :
    ∃ c : Fin 3 → ℝ, c 2 = 0 ∧ ∀ θ : ℝ, lsub (rzR θ) (G + transR L c G0) = G + transR L c G0 := by
  set H := map ofRealHom G0 with hHdef
  set F := map ofRealHom G with hFdef
  have hH := hG0.map ofRealHom
  have lH : MvPolynomial.laplacian H = 0 := by rw [laplacian_map_ofReal, lG0, map_zero]
  have nH : H ≠ 0 := fun h => nG0 (map_injective ofRealHom ofReal_injective
    (by rw [← hHdef, h, map_zero]))
  have hFh : F.IsHomogeneous (L + 1) := hG.map _
  have hFl : MvPolynomial.laplacian F = 0 := by rw [laplacian_map_ofReal, lG, map_zero]
  have hz : ∀ k, k ∉ ({-1, 0, 1} : Finset ℤ) → modeP k F = 0 := fun k hk => by
    by_contra hne
    have := (lam_modes hP hL le_rfl hH rG0 lH nH hG lG hrot
      (by intro h; simp [h] at hk) hne).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  set lam := (J (modeP 1 F)).coeff 0 / (J (Tp L H)).coeff 0
  have h1 : modeP 1 F = C lam * Tp L H :=
    mode1_eq hL hH rG0 lH nH (IsHomogeneous.modeP hFh 1)
      (by rw [rotOp_modeP]; simp) (laplacian_modeP hFl 1)
  have hm1 : modeP (-1) F = C (starRingEnd ℂ lam) * Tm L H := by
    rw [hFdef, modeP_neg_real, ← hFdef, h1, map_mul, map_C, map_conj_Tp (by rw [hHdef,
      map_conj_real])]
  refine ⟨![-2 * lam.re, 2 * lam.im, 0], rfl, fun θ => lsub_real_of ?_⟩
  have ht : map ofRealHom (transR L ![-2 * lam.re, 2 * lam.im, 0] G0) =
      -(modeP 1 F) - modeP (-1) F := by
    rw [map_transR L _ rfl, h1, hm1]
    have ha : ((((![-2 * lam.re, 2 * lam.im, 0] : Fin 3 → ℝ) 0 : ℝ) : ℂ) -
        I * (((![-2 * lam.re, 2 * lam.im, 0] : Fin 3 → ℝ) 1 : ℝ) : ℂ)) / 2 = -lam := by
      apply Complex.ext
      · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.neg_re]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Complex.div_ofNat_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.neg_im]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    have hb : ((((![-2 * lam.re, 2 * lam.im, 0] : Fin 3 → ℝ) 0 : ℝ) : ℂ) +
        I * (((![-2 * lam.re, 2 * lam.im, 0] : Fin 3 → ℝ) 1 : ℝ) : ℂ)) / 2 =
          -(starRingEnd ℂ lam) := by
      apply Complex.ext
      · simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.neg_re, Complex.conj_re]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Complex.div_ofNat_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.neg_im, Complex.conj_im]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    rw [ha, hb, map_neg, map_neg]
    ring
  have hsum := sum_modeP_of hz
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    show (-1 : ℤ) ≠ 0 by norm_num, show (-1 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ 1 by norm_num,
    not_false_eq_true, or_self] at hsum
  have hF : map ofRealHom (G + transR L ![-2 * lam.re, 2 * lam.im, 0] G0) = modeP 0 F := by
    rw [map_add, ← hFdef, ht]; linear_combination -hsum
  rw [hF, lsub_rzC_modeP, zpow_zero, C_1, one_mul]

end Conclude

end PlasmaLean.Fields.PoleJet
