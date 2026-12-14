/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorTranslate
public import PlasmaLean.Theory.Fields.LeadingAxis
public import PlasmaLean.Theory.Fields.QSContinuation
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry

/-!
# The exterior rigidity theorem (note §10–16)

Part of Q-40 (N-219), step (E) of the assembly.

* `lieBracket_of_eqv`: a field commuting with the rotations about a line has vanishing Lie
  bracket with the rotation generator about that line.
* `diag_one_eq_zero_of_decay`: decay `O(‖x‖⁻³)` excludes the dipole order.
* `inner_K_Bf`, `invZ_all`: every multipole is the field of a rotation-invariant harmonic, so it
  has no azimuthal component.
* `series_data`: the Kelvin series of a rotated and translated decaying vacuum field, with the
  rank identity and harmonic potentials at every order.
* `VacuumField.exterior_rigidity_of_poleTest`: **the exterior theorem, given the pole test.** A
  vacuum field on a connected region containing the exterior of a ball, decaying as `O(‖x‖⁻³)`
  and weakly quasisymmetric on one open subset, is rotationally symmetric about a line:
  `[K, B] = 0` and `K · B = 0` on the whole region, `K y = a × (y − c)`, `a ≠ 0`. The pole test
  is discharged in the on-demand module `ExteriorRigidityFull` (`VacuumField.exterior_rigidity`).
-/

open MvPolynomial Filter Topology
open scoped RealInnerProductSpace ENNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open PlasmaLean.Fields.NullCone (Bf Poly BV)
open Matrix

/-! ## The rotation generator -/

/-- `v ↦ a × v` as a continuous linear map. -/
def crossCLM (a : Space) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := cross a
      map_add' := fun v w => by
        apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
        simp [cross, map_add]
      map_smul' := fun t v => by
        apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
        simp [cross, map_smul] }

theorem crossCLM_apply (a v : Space) : crossCLM a v = cross a v := rfl

/-- The unit vector along the `z`-axis. -/
def ezS : Space := EuclideanSpace.single 2 1

theorem rotZ_zero (v : Space) : rotZ 0 v = v := by
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  change rzR 0 *ᵥ WithLp.ofLp v = WithLp.ofLp v
  simp [rzR, Matrix.one_fin_three.symm]

theorem hasDerivAt_rotZ (v : Space) : HasDerivAt (fun θ : ℝ => rotZ θ v) (cross ezS v) 0 := by
  have hfun : (fun θ : ℝ => rotZ θ v) = fun θ =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
        ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := by
    funext θ
    apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
    change rzR θ *ᵥ WithLp.ofLp v = _
    ext i
    fin_cases i <;> simp [rzR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hd : HasDerivAt (fun θ : ℝ =>
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2])
      ![-v 1, v 0, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (((Real.hasDerivAt_cos 0).mul_const (v 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (v 1))).congr_deriv (by simp)
    · exact (((Real.hasDerivAt_sin 0).mul_const (v 0)).add
        ((Real.hasDerivAt_cos 0).mul_const (v 1))).congr_deriv (by simp)
    · simpa using hasDerivAt_const (0 : ℝ) (v 2)
  rw [hfun]
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    0 hd).congr_deriv ?_
  apply (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective
  ext i
  fin_cases i <;> simp [ezS, cross, cross_apply]

/-- **Equivariance gives a vanishing Lie bracket.** If `B` commutes with the rotations
`ρ₀ ∘ R_θ ∘ ρ₀⁻¹` about the line through `c'` with direction `a = ρ₀ e_z` at `y`, then
`[K, B](y) = 0` for `K z = a × (z − c')`. -/
theorem lieBracket_of_eqv {B : Space → Space} (ρ0 : Space ≃ₗᵢ[ℝ] Space)
    (hρc : ∀ a b, ρ0 (cross a b) = cross (ρ0 a) (ρ0 b)) (c' y : Space)
    (hBd : DifferentiableAt ℝ B y)
    (heq : ∀ θ : ℝ, B (c' + ρ0 (rotZ θ (ρ0.symm (y - c')))) = ρ0 (rotZ θ (ρ0.symm (B y)))) :
    VectorField.lieBracket ℝ (fun z => cross (ρ0 ezS) (z - c')) B y = 0 := by
  have hrot : ∀ w : Space, HasDerivAt (fun θ : ℝ => ρ0 (rotZ θ (ρ0.symm w)))
      (cross (ρ0 ezS) w) 0 := fun w => by
    have h := (ρ0.toContinuousLinearEquiv : Space →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_rotZ (ρ0.symm w))
    refine h.congr_deriv ?_
    simp [hρc]
  have hg : HasDerivAt (fun θ : ℝ => c' + ρ0 (rotZ θ (ρ0.symm (y - c'))))
      (cross (ρ0 ezS) (y - c')) 0 := (hrot (y - c')).const_add c'
  have hg0 : c' + ρ0 (rotZ 0 (ρ0.symm (y - c'))) = y := by simp [rotZ_zero]
  have hL := hBd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hg0.symm
  have hR := hrot (B y)
  have hfeq : (B ∘ fun θ : ℝ => c' + ρ0 (rotZ θ (ρ0.symm (y - c')))) =
      fun θ => ρ0 (rotZ θ (ρ0.symm (B y))) := funext heq
  rw [hfeq] at hL
  have hu := hL.unique hR
  have hK : HasFDerivAt (fun z => cross (ρ0 ezS) (z - c')) (crossCLM (ρ0 ezS)) y :=
    (crossCLM (ρ0 ezS)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c')
  rw [VectorField.lieBracket, hK.fderiv, crossCLM_apply, hu, sub_self]

/-! ## Multipole fields -/

theorem Bf_add (L : ℕ) (F G : Poly) (y : Space) : Bf L (F + G) y = Bf L F y + Bf L G y := by
  rw [Bf_eq_BV, Bf_eq_BV, Bf_eq_BV]
  ext i
  simp only [BV, PiLp.add_apply, PiLp.smul_apply, NullCone.evv_apply, smul_eq_mul,
    NullCone.hgradR, NullCone.gradR, map_add, map_mul, map_sub, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **No dipole under `O(‖x‖⁻³)` decay.** -/
theorem diag_one_eq_zero_of_decay {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) (hp0 : ∀ y, p 0 (fun _ => y) = 0) {R C : ℝ}
    (hdec : ∀ x : Space, R < ‖x‖ → ‖‖x‖⁻¹ • u (Potential.inv x)‖ * ‖x‖ ^ 3 ≤ C) (y : Space) :
    p 1 (fun _ => y) = 0 := by
  obtain ⟨a, ha, g, hg, hexp, -⟩ := exists_taylor_param hp 2
  refine diag_zero_of_mpole (R := a⁻¹) (fun x hx => ?_) y
  have hn : 0 < ‖x‖ := (inv_pos.mpr ha).trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hn
  have hinvx : ‖Potential.inv x‖ < a := by
    rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha hx
  set F : ℝ → Space := fun s => (s ^ 2)⁻¹ • (‖s⁻¹ • x‖⁻¹ • u (Potential.inv (s⁻¹ • x))) -
    s • (‖x‖⁻¹ • g (s, Potential.inv x)) with hF
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), F s = mpole p 1 x := by
    have hδ : 0 < min 1 (‖x‖ / (|R| + 1)) := lt_min one_pos (div_pos hn (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    have hs1' : |s| < 1 := by rw [abs_of_pos hs0]; exact hs1.trans_le (min_le_left _ _)
    rw [hF]
    simp only
    rw [field_inv_smul u hs0, hexp (s, Potential.inv x) hs1' hinvx]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      one_smul, hp0, pow_one, mpole]
    simp only [smul_add, smul_smul]
    rw [show (s ^ 2)⁻¹ * (s * ‖x‖⁻¹ * s) = ‖x‖⁻¹ by field_simp,
      show (s ^ 2)⁻¹ * (s * ‖x‖⁻¹ * s ^ 2) = s * ‖x‖⁻¹ by field_simp, add_sub_cancel_right]
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun s : ℝ => (s ^ 2)⁻¹ • (‖s⁻¹ • x‖⁻¹ • u (Potential.inv (s⁻¹ • x))))
        (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun s : ℝ => C / ‖x‖ ^ 3 * s) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun s : ℝ => C / ‖x‖ ^ 3 * s) (𝓝 0) (𝓝 (C / ‖x‖ ^ 3 * 0)) :=
          ((continuous_const.mul continuous_id).tendsto (0 : ℝ))
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hb
      have hδ : 0 < ‖x‖ / (|R| + 1) := div_pos hn (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      obtain ⟨hs0, hs1⟩ := hs
      have hfar : R < ‖s⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_eq_div,
          lt_div_iff₀ hs0]
        have h1 : s * (|R| + 1) < ‖x‖ := by rwa [lt_div_iff₀ (by positivity)] at hs1
        nlinarith [le_abs_self R]
      have h := hdec _ hfar
      have hN : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0]
      have hpos : 0 < ‖s⁻¹ • x‖ ^ 3 := by rw [hN]; positivity
      have h' := (le_div_iff₀ hpos).mpr h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (s ^ 2)⁻¹)]
      calc (s ^ 2)⁻¹ * ‖‖s⁻¹ • x‖⁻¹ • u (Potential.inv (s⁻¹ • x))‖
          ≤ (s ^ 2)⁻¹ * (C / ‖s⁻¹ • x‖ ^ 3) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = C / ‖x‖ ^ 3 * s := by rw [hN]; field_simp
    have t2 : Tendsto (fun s : ℝ => s • (‖x‖⁻¹ • g (s, Potential.inv x))) (𝓝[>] 0) (𝓝 0) := by
      have hgc : ContinuousAt (fun s : ℝ => ‖x‖⁻¹ • g (s, Potential.inv x)) 0 := by
        have h0 : ContinuousAt g ((0 : ℝ), Potential.inv x) :=
          (hg ((0 : ℝ), Potential.inv x) (by simp) hinvx).continuousAt
        exact (h0.comp_of_eq ((continuousAt_id.prodMk (continuousAt_const (y := Potential.inv x)) :
          ContinuousAt (fun s : ℝ => (s, Potential.inv x)) 0)) (by simp)).const_smul (‖x‖⁻¹ : ℝ)
      have := ((continuous_id.tendsto (0 : ℝ)).smul hgc.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    simpa using t1.sub t2
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm)) hlim

/-! ## The leading multipole and its axis -/

/-- **The leading multipole is a field `Bf`**, from the leading potential. -/
theorem mpole_eq_Bf_lead {p : FormalMultilinearSeries ℝ Space Space} {L : ℕ} {H : Poly} {ρ : ℝ}
    (hall : ∀ x : Space, ρ < ‖x‖ → gradient (leadPot (p (L + 1))) x = multipole (p (L + 1)) x ∧
      ⟪x, p (L + 1) (fun _ => x)⟫ = ‖x‖ ^ 2 * MvPolynomial.eval x H)
    {x : Space} (hx : max ρ 0 < ‖x‖) :
    mpole p (L + 1) x = Bf L (C (-((L + 1 : ℕ) : ℝ)⁻¹) * H) x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
  have hev : leadPot (p (L + 1)) =ᶠ[𝓝 x] fun y => ‖y‖ ^ (-((2 * L + 1 : ℕ) : ℝ)) *
      MvPolynomial.eval y (C (-((L + 1 : ℕ) : ℝ)⁻¹) * H) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    have hy0 : 0 < ‖y‖ := (le_max_right _ _).trans_lt hy
    rw [leadPot_eq, (hall y ((le_max_left _ _).trans_lt hy)).2, Real.rpow_neg hy0.le,
      Real.rpow_natCast, map_mul, MvPolynomial.eval_C]
    field_simp
    ring
  have h1 := (hall x ((le_max_left _ _).trans_lt hx)).1
  have h2 : gradient (leadPot (p (L + 1))) x =
      gradient (fun y : Space => ‖y‖ ^ (-((2 * L + 1 : ℕ) : ℝ)) *
      MvPolynomial.eval y (C (-((L + 1 : ℕ) : ℝ)⁻¹) * H)) x := by
    simp only [gradient, hev.fderiv_eq]
  rw [h2, NullCone.gradient_pot _ _ hx0] at h1
  exact h1.symm

theorem rotOp_map_eq (F : Poly) :
    rotOp (MvPolynomial.map Complex.ofRealHom F) =
      MvPolynomial.map Complex.ofRealHom (NullCone.rotGen ![0, 0, 1] F) := by
  simp [rotOp, NullCone.rotGen, pderiv_map]
  ring

theorem rotGen_smul (t : ℝ) (e : Fin 3 → ℝ) (F : Poly) :
    NullCone.rotGen (t • e) F = C t * NullCone.rotGen e F := by
  simp only [NullCone.rotGen, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- **The rotated leading polynomial is axisymmetric about the `z`-axis.** -/
theorem rotOp_lead {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hc : ∀ a b : Fin 3 → ℝ, Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b)) {t : ℝ} {e : Fin 3 → ℝ}
    (hQe : Q *ᵥ ![0, 0, 1] = t • e) {H : Poly} (he : NullCone.rotGen e H = 0) (a : ℝ) :
    rotOp (MvPolynomial.map Complex.ofRealHom (lsub Q (C a * H))) = 0 := by
  rw [rotOp_map_eq, rotGen_lsub hc, hQe, rotGen_smul, NullCone.rotGen_mul, NullCone.rotGen_C, he]
  simp

/-! ## The Kelvin series of a rotated and translated field -/

/-- **Series data of `z ↦ Q⁻¹ B(Q z + c')`.** -/
theorem series_data {D : Set Space} {B : Space → Space} (hB : VacuumField D B) {R C : ℝ}
    (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-2 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) (hQ' : Q * Qᵀ = 1)
    (hc : ∀ a b : Fin 3 → ℝ, Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b)) (c' : Space) :
    ∃ (u : Space → Space) (p : FormalMultilinearSeries ℝ Space Space) (r : ℝ≥0∞) (R' : ℝ),
      HasFPowerSeriesOnBall u p 0 r ∧
      (∀ z : Space, R' < ‖z‖ → ‖z‖⁻¹ • u (Potential.inv z) =
        (matIso Q hQ hQ').symm (B (matIso Q hQ hQ' z + c'))) ∧
      (∀ z : Space, R' < ‖z‖ → HasSum (fun k => mpole p k z)
        ((matIso Q hQ hQ').symm (B (matIso Q hQ hQ' z + c')))) ∧
      (∀ z : Space, R' < ‖z‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) z = 0) ∧
      ∀ n : ℕ, ∃ F : Poly, F.IsHomogeneous n ∧ MvPolynomial.laplacian F = 0 ∧
        ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → mpole p (n + 1) x = Bf n F x := by
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0, ρ0 = matIso Q hQ hQ' := ⟨_, rfl⟩
  rw [← hρ0]
  have hρQ : ∀ y : Space, WithLp.ofLp (ρ0 y) = Q *ᵥ WithLp.ofLp y := fun y => by
    rw [hρ0]; rfl
  have hρc : ∀ a b, ρ0 (cross a b) = cross (ρ0 a) (ρ0 b) := by
    rw [hρ0]; exact matIso_cross hQ hQ' hc
  obtain ⟨B', hB'⟩ : ∃ B' : Space → Space, B' = fun x => B (x + c') := ⟨_, rfl⟩
  set R1 : ℝ := R + 2 * ‖c'‖ with hR1
  have hc0 := norm_nonneg c'
  have hR10 : 0 < R1 := by positivity
  have hfar : ∀ x : Space, R1 < ‖x‖ → R < ‖x + c'‖ ∧ ‖x‖ ≤ 2 * ‖x + c'‖ := fun x hx => by
    have h1 : ‖x‖ - ‖c'‖ ≤ ‖x + c'‖ := by
      have := norm_sub_le (x + c') c'
      simp only [add_sub_cancel_right] at this
      linarith
    constructor <;> linarith
  have hH' : InnerProductSpace.HarmonicOnNhd B' {x | R1 < ‖x‖} := fun x hx => by
    rw [hB']
    exact TauCeti.harmonicAt_comp_add_right_iff.2 (hB.harmonicOnNhd _ (hext (hfar x hx).1))
  have hdec' : ∀ x : Space, R1 < ‖x‖ → ‖B' x‖ ≤ (4 * max C 0) * ‖x‖ ^ (-2 : ℝ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hfar x hx
    have hx0 : 0 < ‖x‖ := hR10.trans hx
    have hy0 : 0 < ‖x + c'‖ := hR.trans h1
    have h3 := hdec _ h1
    rw [Real.rpow_neg hy0.le, Real.rpow_two] at h3
    rw [hB', Real.rpow_neg hx0.le, Real.rpow_two]
    have h4 : (‖x + c'‖ ^ 2)⁻¹ ≤ 4 * (‖x‖ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    calc ‖B (x + c')‖ ≤ C * (‖x + c'‖ ^ 2)⁻¹ := h3
      _ ≤ max C 0 * (‖x + c'‖ ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (4 * (‖x‖ ^ 2)⁻¹) := by gcongr
      _ = 4 * max C 0 * (‖x‖ ^ 2)⁻¹ := by ring
  have hne' : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B' x ≠ 0 := fun ρ => by
    obtain ⟨x, hx, hBx⟩ := hne (ρ + ‖c'‖)
    refine ⟨x - c', ?_, by rw [hB']; simpa using hBx⟩
    have := norm_sub_norm_le x c'
    linarith
  have hrank' : ∀ x : Space, R1 < ‖x‖ → rankForm B' x = 0 := fun x hx => by
    rw [hB', rankForm_comp_add]
    exact hrank _ (hext (hfar x hx).1)
  obtain ⟨p, l, ρ, -, -, ⟨u, r, hu, huB⟩, -, -, hsum, -, -⟩ :=
    exists_leading_multipole hR10 hH' hdec' hne' hrank'
  -- the field `B'` near infinity
  have hopen : IsOpen {x : Space | R1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hev : ∀ x : Space, R1 < ‖x‖ →
      (fun z => ‖z‖⁻¹ • u (Potential.inv z)) =ᶠ[𝓝 x] B' := fun x hx =>
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => huB y hy
  -- the harmonic potentials of `B'`
  have hcurl : ∀ i j : Fin 3, ∀ x : Space, R1 < ‖x‖ →
      curlEntry i j (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0 := by
    intro i j x hx
    rw [(hev x hx).fderiv_eq, hB', fderiv_comp_add_right]
    have hc := (PlasmaLean.Vacuum.curlOp_eq_zero_iff _).1
      (hB.curl_eq_zero _ (hext (hfar x hx).1)) i j
    rw [curlEntry_apply]
    exact sub_eq_zero.mpr hc
  have hdiv : ∀ x : Space, R1 < ‖x‖ →
      divergenceCLM (fderiv ℝ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x) = 0 := by
    intro x hx
    rw [(hev x hx).fderiv_eq, hB', fderiv_comp_add_right]
    have hd := hB.div_eq_zero _ (hext (hfar x hx).1)
    rw [PlasmaLean.Vacuum.fieldDiv, PlasmaLean.Vacuum.divOp_apply] at hd
    rw [← divergence, divergence_apply]
    exact hd
  -- rotate
  obtain ⟨p0, r0, hp0, hdiag⟩ := conj_series hu ρ0
  refine ⟨_, p0, r0, max R1 ρ, hp0, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun n => ?_⟩
  · have hz' : R1 < ‖ρ0 z‖ := by
      rw [LinearIsometryEquiv.norm_map]; exact (le_max_left _ _).trans_lt hz
    rw [field_conj, conjField, huB _ hz', hB']
  · have hz' : ρ < ‖ρ0 z‖ := by
      rw [LinearIsometryEquiv.norm_map]; exact (le_max_right _ _).trans_lt hz
    have h : HasSum (fun k => ρ0.symm (‖ρ0 z‖⁻¹ • p k (fun _ => Potential.inv (ρ0 z))))
        (ρ0.symm (B' (ρ0 z))) :=
      (ρ0.symm.toContinuousLinearEquiv : Space →L[ℝ] Space).hasSum (hsum _ hz')
    have he : ∀ k, mpole p0 k z = ρ0.symm (‖ρ0 z‖⁻¹ • p k (fun _ => Potential.inv (ρ0 z))) :=
      fun k => by rw [mpole_conj ρ0 hdiag, conjField]; rfl
    rw [hB'] at h
    simpa only [he] using h
  · have hz' : R1 < ‖ρ0 z‖ := by
      rw [LinearIsometryEquiv.norm_map]; exact (le_max_left _ _).trans_lt hz
    have hf : (fun z => ‖z‖⁻¹ • (fun y => ρ0.symm (u (ρ0 y))) (Potential.inv z)) =
        conjField ρ0 (fun z => ‖z‖⁻¹ • u (Potential.inv z)) := funext (field_conj ρ0)
    rw [hf, rankForm_conj hρc, rankForm_congr (hev _ hz')]
    exact hrank' _ hz'
  · obtain ⟨F, hF, lF, ρF, hρF⟩ := NullCone.exists_pot hu (ρ₀ := R1) hcurl hdiv
      (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hF hρF
    refine ⟨lsub Q F, IsHomogeneous.lsub hF Q, ?_, ρF, fun x hx => ?_⟩
    · rw [laplacian_lsub Q hQ' F, lF, map_zero]
    · have hx' : ρF < ‖ρ0 x‖ := by rw [LinearIsometryEquiv.norm_map]; exact hx
      rw [mpole_conj ρ0 hdiag, conjField, hρF _ hx', conj_Bf ρ0 Q hρQ]

theorem lsub_one' (F : Poly) : lsub 1 F = F := by
  have h : lsub (1 : Matrix (Fin 3) (Fin 3) ℝ) = AlgHom.id ℝ Poly := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [lsub_X, AlgHom.id_apply, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> simp
  rw [h, AlgHom.id_apply]

theorem lsub_ne_zero {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ' : Q * Qᵀ = 1) {F : Poly} (hF : F ≠ 0) :
    lsub Q F ≠ 0 := fun h => hF (by
  have := congrArg (lsub Qᵀ) h
  rwa [lsub_lsub, hQ', lsub_one', map_zero] at this)

/-! ## No azimuthal component -/

/-- **An invariant harmonic has no azimuthal field.** -/
theorem inner_K_Bf {n : ℕ} {F : Poly} (hF : ∀ θ, lsub (rzR θ) F = F) {x : Space} (hx : x ≠ 0) :
    ⟪cross ezS x, Bf n F x⟫ = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : Space → ℝ,
      g = fun y : Space => ‖y‖ ^ (-((2 * n + 1 : ℕ) : ℝ)) * MvPolynomial.eval y F := ⟨_, rfl⟩
  have hgd : DifferentiableAt ℝ g x := by
    rw [hg]
    exact ((NullCone.contDiffAt_normPow _ hx).mul (NullCone.contDiffAt_eval F x)).differentiableAt
      (by norm_num)
  have hconst : (fun θ : ℝ => g (rotZ θ x)) = fun _ => g x := by
    funext θ
    rw [hg]
    beta_reduce
    rw [LinearIsometryEquiv.norm_map, rotZ_ofLp, ← eval_lsub, hF θ]
  have hd := hgd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_rotZ x) (rotZ_zero x).symm
  have hd' : HasDerivAt (fun θ : ℝ => g (rotZ θ x)) (fderiv ℝ g x (cross ezS x)) 0 := hd
  rw [hconst] at hd'
  have h0 := hd'.unique (hasDerivAt_const 0 (g x))
  have hgr : gradient g x = Bf n F x := by rw [hg]; exact NullCone.gradient_pot n F hx
  rw [← hgr, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
  exact h0

theorem Bf_zero_poly (n : ℕ) (x : Space) : Bf n 0 x = 0 := by
  have h := Bf_add n 0 0 x
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- **Every multipole is the field of an invariant harmonic**, given the induction start. -/
theorem invZ_all (hP : PoleTest) {u : Space → Space}
    {p : FormalMultilinearSeries ℝ Space Space} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r)
    {ρ₀ : ℝ}
    (hR : ∀ x : Space, ρ₀ < ‖x‖ → rankForm (fun z => ‖z‖⁻¹ • u (Potential.inv z)) x = 0)
    {L : ℕ} (hL : 1 ≤ L) (hlow : ∀ k < L + 1, ∀ y, p k (fun _ => y) = 0)
    (hrep : ∀ n : ℕ, ∃ F : Poly, F.IsHomogeneous n ∧ MvPolynomial.laplacian F = 0 ∧
      ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → mpole p (n + 1) x = Bf n F x)
    {H0 : Poly} (hH0 : H0.IsHomogeneous L) (lH0 : MvPolynomial.laplacian H0 = 0) (nH0 : H0 ≠ 0)
    (rH0 : rotOp (map Complex.ofRealHom H0) = 0) {R0 : ℝ}
    (hM0 : ∀ x : Space, R0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x) {G : Poly}
    (hG : ∀ θ, lsub (rzR θ) G = G) {R1 : ℝ}
    (hM1 : ∀ x : Space, R1 < ‖x‖ → mpole p (L + 1 + 1) x = Bf (L + 1) G x) (n : ℕ) :
    ∃ F : Poly, (∀ θ, lsub (rzR θ) F = F) ∧
      ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → mpole p (n + 1) x = Bf n F x := by
  have hE := eqvZ_all hP hp hR hL hlow hrep hH0 lH0 nH0 rH0 hM0 (eqvZ_of_Bf hM1 hG)
  rcases lt_or_ge n L with hn | hn
  · refine ⟨0, fun θ => map_zero _, 0, fun x _ => ?_⟩
    rw [mpole_eq_zero_of_low p (hlow (n + 1) (by omega)), Bf_zero_poly]
    rfl
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · exact ⟨H0, invariant_of_rotOp rH0, R0, hM0⟩
    · exact ⟨G, hG, R1, hM1⟩
  obtain ⟨F, hF, lF, R2, hM2⟩ := hrep (L + j)
  have hM2' : ∀ x : Space, R2 < ‖x‖ → mpole p (L + 1 + j) x = Bf (L + j) F x := fun x hx => by
    rw [show L + 1 + j = L + j + 1 by omega]; exact hM2 x hx
  have hrot := hrot_of_rankLin hp hR (by omega) hlow (fun i _ => hE (L + 1 + i)) hM0 hM2'
  exact ⟨F, invariant_of_lam hP hL hj hH0 rH0 lH0 nH0 hF lF hrot, R2, hM2⟩

/-- **Homogeneity spreads `K · M = 0` from near infinity to all of `ℝ³ ∖ 0`.** -/
theorem inner_K_mpole {p : FormalMultilinearSeries ℝ Space Space} {k : ℕ} {R : ℝ}
    (h : ∀ x : Space, R < ‖x‖ → ⟪cross ezS x, mpole p k x⟫ = 0) {x : Space} (hx : x ≠ 0) :
    ⟪cross ezS x, mpole p k x⟫ = 0 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (|R| + 1) / ‖x‖ := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htx : R < ‖t • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_cancel₀ _ hnx.ne']
    linarith [le_abs_self R]
  have h1 := h (t • x) htx
  rw [show mpole p k = multipole (p k) from rfl, multipole_smul _ ht0, ← crossCLM_apply,
    map_smul, inner_smul_left, inner_smul_right, crossCLM_apply] at h1
  have hc : (t ^ (k + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ht0.ne')
  simp only [RCLike.conj_to_real, mul_eq_zero, ht0.ne', hc, false_or] at h1
  exact h1

/-! ## The exterior theorem -/

/-- The same, with the rank identity `R(B) = 0` on `D` as hypothesis in place of weak
quasisymmetry. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity_of_rank_of_poleTest
    (hP : PoleTest) {D : Set Space} {B : Space → Space} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hrank : ∀ x ∈ D, rankForm B x = 0) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 := by
  -- decay `O(‖x‖⁻²)` outside the ball of radius `R + 1`
  set R2 : ℝ := R + 1 with hR2
  have hR20 : 0 < R2 := by positivity
  have hext2 : {x : Space | R2 < ‖x‖} ⊆ D := fun x hx => hext (by
    have : R2 < ‖x‖ := hx
    change R < ‖x‖
    linarith)
  have hdec2 : ∀ x : Space, R2 < ‖x‖ → ‖B x‖ ≤ max C 0 * ‖x‖ ^ (-2 : ℝ) := by
    intro x hx
    have h1 : 1 ≤ ‖x‖ := by linarith
    calc ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ) := hdec x (by linarith)
      _ ≤ max C 0 * ‖x‖ ^ (-3 : ℝ) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * ‖x‖ ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
          (le_max_right _ _)
  -- step 1: the leading multipole and its axis
  obtain ⟨p, l, ρ, H, e, hl, ⟨u, r, hu, huB⟩, hH, hΔ, hH0, he0, he, hlow, hall⟩ :=
    hB.leading_axisymmetric_of_rank hR20 hext2 hdec2 hne hrank
  -- step 2: no dipole
  have hp1 : ∀ y, p 1 (fun _ => y) = 0 := by
    refine diag_one_eq_zero_of_decay hu (hlow 0 (by omega)) (R := R2) (C := C) (fun x hx => ?_)
    have hx0 : 0 < ‖x‖ := hR20.trans hx
    rw [huB x hx]
    have h3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
      rw [Real.rpow_neg hx0.le]; norm_cast
    have h4 := hdec x (by linarith)
    rw [h3] at h4
    calc ‖B x‖ * ‖x‖ ^ 3 ≤ C * (‖x‖ ^ 3)⁻¹ * ‖x‖ ^ 3 := by gcongr
      _ = C := by field_simp
  obtain ⟨L, rfl⟩ : ∃ L, l = L + 1 := ⟨l - 1, by omega⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    obtain rfl : L = 0 := by omega
    refine hH0 (NullCone.poly_eq_zero_of_eval (ρ := max ρ 0) fun x hx => ?_)
    have hx0 : 0 < ‖x‖ := (le_max_right _ _).trans_lt hx
    have h1 := (hall x ((le_max_left _ _).trans_lt hx)).2.2
    rw [hp1, inner_zero_right] at h1
    have : ‖x‖ ^ 2 ≠ 0 := by positivity
    exact ((mul_eq_zero.mp h1.symm).resolve_left this)
  simp only [Nat.add_sub_cancel] at hH
  -- step 3: the leading field
  obtain ⟨H0, hH0d⟩ : ∃ H0 : Poly, H0 = MvPolynomial.C (-((L + 1 : ℕ) : ℝ)⁻¹) * H := ⟨_, rfl⟩
  have hM : ∀ x : Space, max ρ 0 < ‖x‖ → mpole p (L + 1) x = Bf L H0 x := fun x hx => by
    rw [hH0d]
    exact mpole_eq_Bf_lead (fun y hy => ⟨(hall y hy).2.1, (hall y hy).2.2⟩) hx
  -- step 4: the frame
  obtain ⟨Q, hQ, hQ', t, hc, hQe⟩ := exists_frame he0
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0, ρ0 = matIso Q hQ hQ' := ⟨_, rfl⟩
  have hρQ : ∀ y : Space, WithLp.ofLp (ρ0 y) = Q *ᵥ WithLp.ofLp y := fun y => by
    rw [hρ0]; rfl
  have hρc : ∀ a b, ρ0 (cross a b) = cross (ρ0 a) (ρ0 b) := by
    rw [hρ0]; exact matIso_cross hQ hQ' hc
  have hH0' : (lsub Q H0).IsHomogeneous L := by
    refine IsHomogeneous.lsub ?_ Q
    rw [hH0d]
    simpa using (isHomogeneous_C (Fin 3) (-((L + 1 : ℕ) : ℝ)⁻¹)).mul hH
  have lH0' : MvPolynomial.laplacian (lsub Q H0) = 0 := by
    rw [laplacian_lsub Q hQ', hH0d, C_mul', map_smul, hΔ, smul_zero, map_zero]
  have nH0' : lsub Q H0 ≠ 0 := by
    refine lsub_ne_zero hQ' ?_
    rw [hH0d]
    refine mul_ne_zero ?_ hH0
    rw [Ne, C_eq_zero]
    exact neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have rH0' : rotOp (MvPolynomial.map Complex.ofRealHom (lsub Q H0)) = 0 := by
    rw [hH0d]; exact rotOp_lead hc hQe he (-((L + 1 : ℕ) : ℝ)⁻¹)
  -- step 5: the rotated series, and the order-`l + 1` correction
  obtain ⟨u1, p1, r1, R1, hu1, hB1, -, hr1, hrep1⟩ :=
    series_data hB hR20 hext2 hdec2 hne hrank hQ hQ' hc 0
  rw [← hρ0] at hB1
  obtain ⟨p0, r0, hp0, hdiag0⟩ := conj_series hu ρ0
  have hlow0 : ∀ k < L + 1, ∀ y, p0 k (fun _ => y) = 0 := fun k hk y => by
    rw [hdiag0, hlow k hk, map_zero]
  obtain ⟨Ra, hRa⟩ := translate_mpole hp0 hu1 0 (ρ := max R1 R2) (fun x hx => by
    have hx1 : R1 < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hx2 : R2 < ‖ρ0 x‖ := by
      rw [LinearIsometryEquiv.norm_map]; exact (le_max_right _ _).trans_lt hx
    rw [hB1 x hx1, add_zero, add_zero, field_conj, conjField, huB _ hx2]) hlow0
  have hD0 : ∀ x : Space, HasDerivAt (fun s : ℝ => mpole p0 (L + 1) (x + s • (0 : Space))) 0 0 :=
    fun x => by simp only [smul_zero, add_zero]; exact hasDerivAt_const _ _
  have hlow1 : ∀ k < L + 1, ∀ y, p1 k (fun _ => y) = 0 := fun k hk y =>
    diag_zero_of_mpole (fun x hx => (hRa x hx 0 (hD0 x)).1 k hk) y
  have hM1 : ∀ x : Space, max Ra (max ρ 0) < ‖x‖ → mpole p1 (L + 1) x = Bf L (lsub Q H0) x := by
    intro x hx
    have hx' : max ρ 0 < ‖ρ0 x‖ := by
      rw [LinearIsometryEquiv.norm_map]; exact (le_max_right _ _).trans_lt hx
    rw [(hRa x ((le_max_left _ _).trans_lt hx) 0 (hD0 x)).2.1, mpole_conj ρ0 hdiag0, conjField,
      hM _ hx', conj_Bf ρ0 Q hρQ]
  obtain ⟨F1, hF1, lF1, RF1, hRF1⟩ := hrep1 (L + 1)
  obtain ⟨c, -, hinv⟩ := exists_correction hP hu1 hr1 hL hlow1 hH0' lH0' nH0' rH0' hF1 lF1 hM1 hRF1
  -- step 6: the translated series
  obtain ⟨cv, hcv⟩ : ∃ cv : Space, cv = WithLp.toLp 2 c := ⟨_, rfl⟩
  obtain ⟨u2, p2, r2, R3, hu2, hB2, hs2, hr2, hrep2⟩ :=
    series_data hB hR20 hext2 hdec2 hne hrank hQ hQ' hc (ρ0 cv)
  rw [← hρ0] at hB2 hs2
  obtain ⟨Rb, hRb⟩ := translate_mpole hu1 hu2 cv (ρ := max R3 (R1 + ‖cv‖)) (fun x hx => by
    have hx3 : R3 < ‖x‖ := (le_max_left _ _).trans_lt hx
    have hx1 : R1 < ‖x + cv‖ := by
      have := norm_sub_le (x + cv) cv
      simp only [add_sub_cancel_right] at this
      linarith [le_max_right R3 (R1 + ‖cv‖)]
    rw [hB2 x hx3, hB1 _ hx1, add_zero, map_add]) hlow1
  set Rt : ℝ := max (max Rb (max Ra (max ρ 0))) RF1 with hRt
  have hderiv : ∀ x : Space, Rt < ‖x‖ → HasDerivAt (fun s : ℝ => mpole p1 (L + 1) (x + s • cv))
      (Bf (L + 1) (transR L c (lsub Q H0)) x) 0 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx
      linarith [le_max_left (max Rb (max Ra (max ρ 0))) RF1,
        le_max_right Rb (max Ra (max ρ 0)), le_max_right Ra (max ρ 0), le_max_right ρ 0]
    have hd := hasDerivAt_Bf L (lsub Q H0) cv hx0
    rw [hcv] at hd ⊢
    refine hd.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ => ‖x + s • WithLp.toLp 2 c‖) 0 := by fun_prop
    have hlt : max Ra (max ρ 0) < ‖x + (0 : ℝ) • WithLp.toLp 2 c‖ := by
      rw [zero_smul, add_zero]
      linarith [le_max_right Rb (max Ra (max ρ 0)), le_max_left (max Rb (max Ra (max ρ 0))) RF1]
    filter_upwards [hcont.eventually (lt_mem_nhds hlt)] with s hs
    exact hM1 _ hs
  have hM2 : ∀ x : Space, Rt < ‖x‖ →
      mpole p2 (L + 1 + 1) x = Bf (L + 1) (F1 + transR L c (lsub Q H0)) x := by
    intro x hx
    have hxb : Rb < ‖x‖ := by
      linarith [le_max_left Rb (max Ra (max ρ 0)), le_max_left (max Rb (max Ra (max ρ 0))) RF1]
    have hxf : RF1 < ‖x‖ := by linarith [le_max_right (max Rb (max Ra (max ρ 0))) RF1]
    rw [(hRb x hxb _ (hderiv x hx)).2.2, hRF1 x hxf, Bf_add]
  have hlow2 : ∀ k < L + 1, ∀ y, p2 k (fun _ => y) = 0 := by
    intro k hk y
    refine diag_zero_of_mpole (R := Rt) (fun x hx => ?_) y
    have hxb : Rb < ‖x‖ := by
      linarith [le_max_left Rb (max Ra (max ρ 0)), le_max_left (max Rb (max Ra (max ρ 0))) RF1]
    exact (hRb x hxb _ (hderiv x hx)).1 k hk
  have hM20 : ∀ x : Space, Rt < ‖x‖ → mpole p2 (L + 1) x = Bf L (lsub Q H0) x := by
    intro x hx
    have hxb : Rb < ‖x‖ := by
      linarith [le_max_left Rb (max Ra (max ρ 0)), le_max_left (max Rb (max Ra (max ρ 0))) RF1]
    have hxa : max Ra (max ρ 0) < ‖x‖ := by
      linarith [le_max_right Rb (max Ra (max ρ 0)), le_max_left (max Rb (max Ra (max ρ 0))) RF1]
    rw [(hRb x hxb _ (hderiv x hx)).2.1, hM1 x hxa]
  -- step 7: every multipole is equivariant
  have hall2 := eqvZ_all hP hu2 hr2 hL hlow2 hrep2 hH0' lH0' nH0' rH0' hM20
    (eqvZ_of_Bf hM2 hinv)
  have hinvall := invZ_all hP hu2 hr2 hL hlow2 hrep2 hH0' lH0' nH0' rH0' hM20 hinv hM2
  -- step 8: the field is equivariant far out
  set c' : Space := ρ0 cv with hc'
  have hfar : ∀ z : Space, R3 < ‖z‖ → ∀ θ : ℝ,
      ρ0.symm (B (ρ0 (rotZ θ z) + c')) = rotZ θ (ρ0.symm (B (ρ0 z + c'))) := by
    intro z hz θ
    have hz' : R3 < ‖rotZ θ z‖ := by rw [LinearIsometryEquiv.norm_map]; exact hz
    have h1 := hs2 _ hz'
    have h2 := ((rotZ θ).toContinuousLinearEquiv : Space →L[ℝ] Space).hasSum (hs2 z hz)
    have h3 : (fun k => mpole p2 k (rotZ θ z)) =
        fun k => ((rotZ θ).toContinuousLinearEquiv : Space →L[ℝ] Space) (mpole p2 k z) :=
      funext fun k => hall2 k θ z
    rw [h3] at h1
    exact h1.unique h2
  -- step 9: the Lie bracket vanishes far out
  set Rf : ℝ := max R3 R2 + ‖c'‖ with hRf
  have hbr : ∀ y : Space, Rf < ‖y‖ →
      VectorField.lieBracket ℝ (fun z => cross (ρ0 ezS) (z - c')) B y = 0 := by
    intro y hy
    have hyD : y ∈ D := hext2 (by
      change R2 < ‖y‖; linarith [le_max_right R3 R2, norm_nonneg c'])
    have hBd : DifferentiableAt ℝ B y :=
      (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hyD)).differentiableAt (by norm_num)
    refine lieBracket_of_eqv ρ0 hρc c' y hBd fun θ => ?_
    have hz : R3 < ‖ρ0.symm (y - c')‖ := by
      rw [LinearIsometryEquiv.norm_map]
      have := norm_sub_norm_le y c'
      linarith [le_max_left R3 R2]
    have h1 := congrArg ρ0 (hfar _ hz θ)
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      sub_add_cancel, add_comm] at h1
    exact h1
  -- and has no azimuthal component far out
  have hKB : ∀ y : Space, Rf < ‖y‖ → ⟪cross (ρ0 ezS) (y - c'), B y⟫ = 0 := by
    intro y hy
    obtain ⟨z, hz⟩ : ∃ z, z = ρ0.symm (y - c') := ⟨_, rfl⟩
    have hzn : max R3 R2 < ‖z‖ := by
      rw [hz, LinearIsometryEquiv.norm_map]
      have := norm_sub_norm_le y c'
      linarith
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hzn
      linarith [le_max_right R3 R2]
    have hsum := (innerSL ℝ (cross ezS z)).hasSum (hs2 z ((le_max_left _ _).trans_lt hzn))
    have hterm : ∀ k, innerSL ℝ (cross ezS z) (mpole p2 k z) = 0 := by
      intro k
      rw [innerSL_apply_apply]
      rcases k with _ | n
      · rw [mpole_eq_zero_of_low p2 (hlow2 0 (by omega))]
        simp
      · obtain ⟨F, hF, Rn, hRn⟩ := hinvall n
        refine inner_K_mpole (R := max Rn 0) (fun x hx => ?_) hz0
        have hx0 : x ≠ 0 := norm_pos_iff.mp ((le_max_right _ _).trans_lt hx)
        rw [hRn x ((le_max_left _ _).trans_lt hx)]
        exact inner_K_Bf hF hx0
    have hf : (fun k => innerSL ℝ (cross ezS z) (mpole p2 k z)) = fun _ => 0 := funext hterm
    rw [hf] at hsum
    have h0 := hsum.unique hasSum_zero
    have hy' : ρ0 z + c' = y := by rw [hz, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
    have hyz : y - c' = ρ0 z := by rw [hz, LinearIsometryEquiv.apply_symm_apply]
    rw [hy', innerSL_apply_apply] at h0
    rw [hyz, ← hρc]
    calc ⟪ρ0 (cross ezS z), B y⟫ = ⟪ρ0 (cross ezS z), ρ0 (ρ0.symm (B y))⟫ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact h0
  -- step 10: continuation
  obtain ⟨y0, hy0, -⟩ := hne Rf
  have hK : AnalyticOnNhd ℝ (fun z => cross (ρ0 ezS) (z - c')) D := fun z _ => by
    change AnalyticAt ℝ (fun z => crossCLM (ρ0 ezS) (z - c')) z
    exact ((crossCLM (ρ0 ezS)).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hy0D : y0 ∈ D := hext2 (by
    change R2 < ‖y0‖; linarith [le_max_right R3 R2, norm_nonneg c'])
  refine ⟨c', ρ0 ezS, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · intro h0
    have := congrArg norm h0
    simp [ezS] at this
  · refine hB.lieBracket_eq_zero_of_eventually hD hK hy0D ?_ x hx
    exact Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hy0) fun y hy => hbr y hy
  · refine hB.inner_eq_zero_of_eventually hD hK hy0D ?_ x hx
    exact Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hy0) fun y hy => hKB y hy

/-- **The exterior rigidity theorem (note §10–16), given the pole test.** A vacuum field on a
connected region containing the exterior of a ball, decaying as `O(‖x‖⁻³)`, not eventually zero,
and weakly quasisymmetric on a nonempty open subset, is rotationally symmetric about a line:
`[K, B] = 0` and `K · B = 0` on the whole region for `K y = a × (y − c)` with `a ≠ 0`. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_rigidity_of_poleTest (hP : PoleTest)
    {D T : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hne : ∀ ρ : ℝ, ∃ x : Space, ρ < ‖x‖ ∧ B x ≠ 0) (hTD : T ⊆ D) (hT : IsOpen T)
    {x₀ : Space} (hx₀ : x₀ ∈ T) (h : WeakQS B ξ ψ T) (hψ : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x) :
    ∃ c a : Space, a ≠ 0 ∧ ∀ x ∈ D,
      VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧ ⟪cross a (x - c), B x⟫ = 0 :=
  hB.exterior_rigidity_of_rank_of_poleTest hP hD hR hext hdec hne
    (hB.rankForm_eq_zero_of_weakQS hD hTD hT hx₀ h hψ)

end PlasmaLean.Fields.PoleJet
