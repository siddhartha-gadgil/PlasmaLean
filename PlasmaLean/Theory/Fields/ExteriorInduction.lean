/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorLink

/-!
# The induction on the order (note §13–15, assembly)

Part of Q-40 (N-219), step (E) of the assembly. All statements are in the frame where the
leading harmonic is axisymmetric about the `z`-axis, and take the pole test `PoleTest` as a
hypothesis.

* `EqvZ M`: the field `M` commutes with every rotation about the `z`-axis.
* `invariant_of_rotOp`: a real polynomial annihilated by the infinitesimal rotation is invariant.
* `eqvZ_of_Bf`: a multipole that is far out the field `Bf n F` of an invariant `F` is equivariant.
* `hrot_of_rankLin`: equivariance of the orders below `l + j` makes the linearized rank
  numerator `Lam` of order `j` rotation invariant.
* `exists_correction`: at the first order the harmonic is invariant after adding a transverse
  translation polynomial.
* `eqvZ_all`: **if the orders `l` and `l + 1` are equivariant, every order is.**
-/

open MvPolynomial
open scoped RealInnerProductSpace ENNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open PlasmaLean.Fields.NullCone (Bf Poly mpole_equivariant)

/-- The field `M` commutes with the rotations about the `z`-axis. -/
def EqvZ (M : Space → Space) : Prop := ∀ (θ : ℝ) (y : Space), M (rotZ θ y) = rotZ θ (M y)

/-- **Axisymmetric polynomials are invariant.** -/
theorem invariant_of_rotOp {G : Poly} (hG : rotOp (map Complex.ofRealHom G) = 0) (θ : ℝ) :
    lsub (rzR θ) G = G := by
  set F := map Complex.ofRealHom G
  have hv : ∀ k ∈ modeSet F, rotOp (C (Complex.I * k) * modeP k F) =
      C (Complex.I * k) * (C (Complex.I * k) * modeP k F) := fun k _ => by
    rw [rotOp_C_mul, rotOp_modeP]
  have hs : ∑ k ∈ modeSet F, C (Complex.I * k) * modeP k F = 0 := by
    rw [← hG]
    conv_rhs => rw [← sum_modeP F]
    rw [rotOp_sum]
    exact Finset.sum_congr rfl fun k _ => (rotOp_modeP k F).symm
  have h0 := modes_eq_zero hv hs
  have hz : ∀ k, k ∉ ({0} : Finset ℤ) → modeP k F = 0 := fun k hk => by
    by_cases hm : k ∈ modeSet F
    · have h := h0 k hm
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by simpa using hk : k ≠ 0)
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd (C_eq_zero.mp h') (mul_ne_zero Complex.I_ne_zero hk0)
      · exact h'
    · exact modeP_eq_zero hm
  refine lsub_real_of ?_
  change lsub (rzC θ) F = F
  conv_lhs => rw [← sum_modeP_of hz]
  conv_rhs => rw [← sum_modeP_of hz]
  simp [lsub_rzC_modeP]

open Matrix in
theorem rotZ_ofLp (θ : ℝ) (y : Space) : WithLp.ofLp (rotZ θ y) = rzR θ *ᵥ WithLp.ofLp y := rfl

theorem Bf_rotZ {n : ℕ} {F : Poly} (hF : ∀ θ, lsub (rzR θ) F = F) (θ : ℝ) (y : Space) :
    Bf n F (rotZ θ y) = rotZ θ (Bf n F y) := by
  have h := conj_Bf (rotZ θ) (rzR θ) (rotZ_ofLp θ) n F y
  rw [hF θ] at h
  rw [← h, LinearIsometryEquiv.apply_symm_apply]

theorem mpole_eq_zero_of_low (p : FormalMultilinearSeries ℝ Space Space) {k : ℕ}
    (hk : ∀ y, p k (fun _ => y) = 0) : mpole p k = 0 := by
  funext y
  simp [mpole, hk]

/-- **A multipole equal far out to the field of an invariant harmonic is equivariant.** -/
theorem eqvZ_of_Bf {p : FormalMultilinearSeries ℝ Space Space} {n : ℕ} {F : Poly} {R : ℝ}
    (hM : ∀ x : Space, R < ‖x‖ → mpole p (n + 1) x = Bf n F x) (hF : ∀ θ, lsub (rzR θ) F = F) :
    EqvZ (mpole p (n + 1)) := fun θ y =>
  mpole_equivariant p (n + 1) (rotZ θ) (R := R) (fun y hy => by
    rw [hM y hy, hM _ (by rwa [LinearIsometryEquiv.norm_map]), Bf_rotZ hF]) y

open Filter Topology in
/-- **The rank identity at order `j` gives a rotation-invariant `Lam`.** -/
theorem hrot_of_rankLin {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0)
    {L j : ℕ} (hj : 1 ≤ j) (hlow : ∀ k < L + 1, ∀ y, p k (fun _ => y) = 0)
    (heq : ∀ i < j, EqvZ (mpole p (L + 1 + i))) {H0 F : Poly} {R0 R1 : ℝ}
    (hM0 : ∀ x : Space, R0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x)
    (hM1 : ∀ x : Space, R1 < ‖x‖ → mpole p (L + 1 + j) x = Bf (L + j) F x) (θ : ℝ) :
    Lam L j (map Complex.ofRealHom H0) (lsub (rzC θ) (map Complex.ofRealHom F)) =
      Lam L j (map Complex.ofRealHom H0) (map Complex.ofRealHom F) := by
  obtain ⟨R2, -, h⟩ := rankLin_conj_eq hp hlow hj hR (rotZ_cross θ) (fun i hi => heq i hi θ)
  have hmap : map Complex.ofRealHom (lsub (rzR θ) F) = lsub (rzC θ) (map Complex.ofRealHom F) := by
    rw [map_lsub]; rfl
  rw [← hmap]
  refine lam_eq_of_rankLin (ρ := max R2 (max R0 R1)) fun x hx => ?_
  have hx2 : R2 < ‖x‖ := (le_max_left _ _).trans_lt hx
  have hopen : IsOpen {z : Space | max R2 (max R0 R1) < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  have hnear : ∀ᶠ z in 𝓝 x, max R2 (max R0 R1) < ‖z‖ := hopen.mem_nhds hx
  have hA : mpole p (L + 1) =ᶠ[𝓝 x] Bf L H0 := by
    filter_upwards [hnear] with z hz
    exact hM0 z ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hz))
  have hB : mpole p (L + 1 + j) =ᶠ[𝓝 x] Bf (L + j) F := by
    filter_upwards [hnear] with z hz
    exact hM1 z ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz))
  have hC : conjField (rotZ θ) (mpole p (L + 1 + j)) =ᶠ[𝓝 x] Bf (L + j) (lsub (rzR θ) F) := by
    filter_upwards [hnear] with z hz
    have hz' : R1 < ‖rotZ θ z‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz)
    rw [conjField, hM1 _ hz', conj_Bf (rotZ θ) (rzR θ) (rotZ_ofLp θ)]
  rw [← rankLin_congr hA hC, ← rankLin_congr hA hB]
  exact h x hx2

open Filter Topology in
/-- **The first correction is a translation** (note §15). -/
theorem exists_correction (hP : PoleTest) {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0)
    {L : ℕ} (hL : 1 ≤ L) (hlow : ∀ k < L + 1, ∀ y, p k (fun _ => y) = 0) {H0 F : Poly}
    (hH0 : H0.IsHomogeneous L) (lH0 : MvPolynomial.laplacian H0 = 0) (nH0 : H0 ≠ 0)
    (rH0 : rotOp (map Complex.ofRealHom H0) = 0) (hF : F.IsHomogeneous (L + 1))
    (lF : MvPolynomial.laplacian F = 0) {R0 R1 : ℝ}
    (hM0 : ∀ x : Space, R0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x)
    (hM1 : ∀ x : Space, R1 < ‖x‖ → mpole p (L + 1 + 1) x = Bf (L + 1) F x) :
    ∃ c : Fin 3 → ℝ, c 2 = 0 ∧ ∀ θ : ℝ, lsub (rzR θ) (F + transR L c H0) = F + transR L c H0 :=
  correction_of_lam hP hL hH0 rH0 lH0 nH0 hF lF
    (hrot_of_rankLin hp hR le_rfl hlow (fun i hi => by
      obtain rfl : i = 0 := by omega
      exact eqvZ_of_Bf hM0 (invariant_of_rotOp rH0)) hM0 hM1)

/-- **Equivariance of every order** (note §13–15). If the leading harmonic is axisymmetric about
the `z`-axis and the order `l + 1` is equivariant, then every multipole is equivariant. -/
theorem eqvZ_all (hP : PoleTest) {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0)
    {L : ℕ} (hL : 1 ≤ L) (hlow : ∀ k < L + 1, ∀ y, p k (fun _ => y) = 0)
    (hrep : ∀ n : ℕ, ∃ F : Poly, F.IsHomogeneous n ∧ MvPolynomial.laplacian F = 0 ∧
      ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → mpole p (n + 1) x = Bf n F x)
    {H0 : Poly} (hH0 : H0.IsHomogeneous L) (lH0 : MvPolynomial.laplacian H0 = 0) (nH0 : H0 ≠ 0)
    (rH0 : rotOp (map Complex.ofRealHom H0) = 0) {R0 : ℝ}
    (hM0 : ∀ x : Space, R0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x)
    (h1 : EqvZ (mpole p (L + 1 + 1))) (n : ℕ) : EqvZ (mpole p n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_or_ge n (L + 1) with hn | hn
  · rw [mpole_eq_zero_of_low p (hlow n hn)]
    intro θ y
    simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · exact eqvZ_of_Bf hM0 (invariant_of_rotOp rH0)
    · exact h1
  obtain ⟨F, hF, lF, R1, hM1⟩ := hrep (L + j)
  have hM1' : ∀ x : Space, R1 < ‖x‖ → mpole p (L + 1 + j) x = Bf (L + j) F x := fun x hx => by
    rw [show L + 1 + j = L + j + 1 by omega]; exact hM1 x hx
  have hrot := hrot_of_rankLin hp hR (by omega) hlow
    (fun i hi => ih (L + 1 + i) (by omega)) hM0 hM1'
  have hinv := invariant_of_lam hP hL hj hH0 rH0 lH0 nH0 hF lF hrot
  rw [show L + 1 + j = L + j + 1 by omega]
  exact eqvZ_of_Bf hM1 hinv

end PlasmaLean.Fields.PoleJet
