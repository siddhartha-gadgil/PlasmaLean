/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorInduction

/-!
# Translating the origin (note §15, assembly)

Part of Q-40 (N-219), step (E) of the assembly.

* `coeff_zero_of_tendsto`: a polynomial `Σ_{k ≤ m} s^k a_k` that is `o(s^m)` as `s → 0⁺` vanishes.
* `translate_mpole`: **re-expansion about a translated origin.** If `B'(x) = B(x + c)` near
  infinity, and the multipoles `M_k` of `B` vanish below `l`, then those of `B'` vanish below
  `l`, `M'_l = M_l`, and `M'_{l+1} = M_{l+1} + D M_l · c`.
-/

open MvPolynomial Filter Topology
open scoped RealInnerProductSpace ENNReal

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank
open PlasmaLean.Fields.NullCone (Bf Poly)

/-! ## Coefficients of a small polynomial -/

theorem coeff_zero_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (a : ℕ → E)
    (h : Tendsto (fun s : ℝ => (s ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1), s ^ k • a k) (𝓝[>] 0)
      (𝓝 0)) : ∀ k ≤ m, a k = 0 := by
  induction m generalizing a with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [pow_zero, inv_one, one_smul, zero_add, Finset.range_one, Finset.sum_singleton]
      at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  | succ m ih =>
    set P : ℝ → E := fun s => ∑ k ∈ Finset.range (m + 2), s ^ k • a k with hPdef
    have hcont : Continuous P := by
      simp only [hPdef]
      fun_prop
    have hP0 : P 0 = a 0 := by
      simp only [hPdef, Finset.sum_range_succ', pow_zero, one_smul]
      simp
    have hlim1 : Tendsto P (𝓝[>] 0) (𝓝 (a 0)) := by
      rw [← hP0]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have hpow : Tendsto (fun s : ℝ => s ^ (m + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => s ^ (m + 1)) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_pow (m + 1)).tendsto (0 : ℝ))
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hlim2 : Tendsto P (𝓝[>] 0) (𝓝 0) := by
      have h2 := hpow.smul h
      rw [smul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hs)), one_smul]
    have ha0 : a 0 = 0 := tendsto_nhds_unique hlim1 hlim2
    have hrest := ih (fun k => a (k + 1)) (by
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := ne_of_gt hs
      rw [Finset.sum_range_succ' _ (m + 1), ha0, smul_zero, add_zero]
      have e : ∀ x : ℕ, s ^ (x + 1) • a (x + 1) = s • (s ^ x • a (x + 1)) := fun x => by
        rw [pow_succ, mul_comm, smul_smul]
      simp only [e]
      rw [← Finset.smul_sum, smul_smul]
      congr 1
      field_simp
      ring)
    intro k hk
    rcases k with _ | k
    · exact ha0
    · exact hrest k (by omega)

/-! ## Re-expansion about a translated origin -/

theorem field_inv_smul (u : Space → Space) {s : ℝ} (hs : 0 < s) (x : Space) :
    ‖s⁻¹ • x‖⁻¹ • u (Potential.inv (s⁻¹ • x)) = (s * ‖x‖⁻¹) • u (s • Potential.inv x) := by
  rw [inv_smul_apply (inv_ne_zero hs.ne'), inv_inv, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hs, mul_inv, inv_inv]

theorem sum_low_mpole (p : FormalMultilinearSeries ℝ Space Space) {l : ℕ}
    (hlow : ∀ k < l, ∀ y, p k (fun _ => y) = 0) (s : ℝ) (y : Space) :
    ∑ k ∈ Finset.range (l + 2), s ^ k • p k (fun _ => y) =
      s ^ l • p l (fun _ => y) + s ^ (l + 1) • p (l + 1) (fun _ => y) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
    rw [hlow k (Finset.mem_range.mp hk), smul_zero]), zero_add]

/-- **Re-expansion about a translated origin.** If `‖x‖⁻¹ u'(x/‖x‖²) = B(x + c)` near infinity,
where `B x = ‖x‖⁻¹ u(x/‖x‖²)` has multipoles `M_k` vanishing below `l`, then far out the
multipoles `M'_k` of the translated field vanish below `l`, `M'_l = M_l`, and
`M'_{l+1} = M_{l+1} + d/ds M_l(x + s c)|₀`. -/
theorem translate_mpole {u u' : Space → Space} {p p' : FormalMultilinearSeries ℝ Space Space}
    {r r' : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) (hp' : HasFPowerSeriesOnBall u' p' 0 r')
    (c : Space) {ρ : ℝ}
    (hA : ∀ x : Space, ρ < ‖x‖ →
      ‖x‖⁻¹ • u' (Potential.inv x) = ‖x + c‖⁻¹ • u (Potential.inv (x + c)))
    {l : ℕ} (hlow : ∀ k < l, ∀ y, p k (fun _ => y) = 0) :
    ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → ∀ D : Space,
      HasDerivAt (fun s : ℝ => mpole p l (x + s • c)) D 0 →
      (∀ k < l, mpole p' k x = 0) ∧ mpole p' l x = mpole p l x ∧
        mpole p' (l + 1) x = mpole p (l + 1) x + D := by
  obtain ⟨a', ha', g', hg', hexp', -⟩ := exists_taylor_param hp' (l + 2)
  obtain ⟨a, ha, g, hg, hexp, -⟩ := exists_taylor_param hp (l + 2)
  refine ⟨max (a⁻¹ + 1) (a'⁻¹ + 1), fun x hx D hD => ?_⟩
  have hxa : a⁻¹ < ‖x‖ := by linarith [le_max_left (a⁻¹ + 1) (a'⁻¹ + 1)]
  have hxa' : a'⁻¹ < ‖x‖ := by linarith [le_max_right (a⁻¹ + 1) (a'⁻¹ + 1)]
  have hn : 0 < ‖x‖ := (inv_pos.mpr ha).trans hxa
  have hx0 : x ≠ 0 := norm_pos_iff.mp hn
  have hinvx : ‖Potential.inv x‖ < a' := by
    rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha' hxa'
  -- the coefficients
  obtain ⟨e, he⟩ : ∃ e : ℕ → Space, e = fun k => if k = l then mpole p l x else
    if k = l + 1 then mpole p (l + 1) x + D else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Space, b = fun k => mpole p' k x - e k := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Space, G = fun s => ‖x + s • c‖⁻¹ •
    g (s, Potential.inv (x + s • c)) - ‖x‖⁻¹ • g' (s, Potential.inv x) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → Space, W = fun s => (s⁻¹ • (mpole p l (x + s • c) -
    mpole p l x) - D) + (mpole p (l + 1) (x + s • c) - mpole p (l + 1) x) + s • G s :=
    ⟨_, rfl⟩
  -- continuity in `s`
  have hline : Continuous fun s : ℝ => x + s • c := by fun_prop
  have hnormc : Tendsto (fun s : ℝ => ‖x + s • c‖) (𝓝 0) (𝓝 ‖x‖) := by
    have := (continuous_norm.comp hline).tendsto 0
    simpa [Function.comp_def] using this
  have hev1 : ∀ᶠ s in 𝓝 (0 : ℝ), a⁻¹ < ‖x + s • c‖ := hnormc.eventually (lt_mem_nhds hxa)
  have hGc : ContinuousAt G 0 := by
    have h1 : ContinuousAt (fun s : ℝ => ‖x + s • c‖⁻¹) 0 :=
      ((continuous_norm.comp hline).continuousAt).inv₀ (by simpa using hn.ne')
    have hinv : ContinuousAt (fun s : ℝ => Potential.inv (x + s • c)) 0 :=
      (inv_contDiffAt_top hx0).continuousAt.comp_of_eq hline.continuousAt (by simp)
    have h2 : ContinuousAt (fun s : ℝ => g (s, Potential.inv (x + s • c))) 0 := by
      have hgc : ContinuousAt g ((0 : ℝ), Potential.inv x) := by
        refine (hg ((0 : ℝ), Potential.inv x) (by simp) ?_).continuousAt
        rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha hxa
      exact hgc.comp_of_eq (continuousAt_id.prodMk hinv) (by simp)
    have h3 : ContinuousAt (fun s : ℝ => g' (s, Potential.inv x)) 0 := by
      have hgc : ContinuousAt g' ((0 : ℝ), Potential.inv x) :=
        (hg' ((0 : ℝ), Potential.inv x) (by simp) hinvx).continuousAt
      exact hgc.comp_of_eq (continuousAt_id.prodMk continuousAt_const) (by simp)
    rw [hGdef]
    exact (h1.smul h2).sub (h3.const_smul ‖x‖⁻¹)
  -- the limit
  have hlim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have t1 : Tendsto (fun s : ℝ => s⁻¹ • (mpole p l (x + s • c) - mpole p l x) - D)
        (𝓝[>] 0) (𝓝 0) := by
      have := hD.tendsto_slope_zero_right
      simp only [zero_add, zero_smul, add_zero] at this
      simpa using this.sub_const D
    have t2 : Tendsto (fun s : ℝ => mpole p (l + 1) (x + s • c) - mpole p (l + 1) x)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ => mpole p (l + 1) (x + s • c)) 0 :=
        (mpole_contDiffAt p (l + 1) hx0).continuousAt.comp_of_eq hline.continuousAt (by simp)
      have := (hc.tendsto.sub_const (mpole p (l + 1) x)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have t3 : Tendsto (fun s : ℝ => s • G s) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_id.tendsto (0 : ℝ)).smul hGc.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have := (t1.add t2).add t3
    simpa [hWdef] using this
  -- the expansion
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s ^ (l + 1))⁻¹ •
      ∑ k ∈ Finset.range (l + 1 + 1), s ^ k • b k = W s := by
    have hδ : 0 < min 1 (‖x‖ / (|ρ| + 1)) := lt_min one_pos (div_pos hn (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hδ, nhdsWithin_le_nhds hev1] with s hs hsa
    obtain ⟨hs0, hs1⟩ := hs
    have hsne : s ≠ 0 := hs0.ne'
    have hs1' : |s| < 1 := by rw [abs_of_pos hs0]; exact hs1.trans_le (min_le_left _ _)
    set y := x + s • c with hy
    have hya : ‖Potential.inv y‖ < a := by
      rw [Potential.norm_inv]; exact inv_lt_of_inv_lt₀ ha hsa
    have hfar : ρ < ‖s⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0, inv_mul_eq_div, lt_div_iff₀ hs0]
      have h1 : s * (|ρ| + 1) < ‖x‖ := by
        have := hs1.trans_le (min_le_right _ _)
        rwa [lt_div_iff₀ (by positivity)] at this
      nlinarith [le_abs_self ρ]
    have h1 := hA _ hfar
    have hsy : s⁻¹ • x + c = s⁻¹ • y := by
      rw [hy, smul_add, smul_smul, inv_mul_cancel₀ hsne, one_smul]
    rw [hsy, field_inv_smul u hs0, field_inv_smul u' hs0, hexp (s, Potential.inv y) hs1' hya,
      hexp' (s, Potential.inv x) hs1' hinvx, sum_low_mpole p hlow] at h1
    simp only at h1
    -- cancel `s`
    have h2 : ‖x‖⁻¹ • ((∑ k ∈ Finset.range (l + 2), s ^ k • p' k (fun _ => Potential.inv x)) +
        s ^ (l + 2) • g' (s, Potential.inv x)) = ‖y‖⁻¹ • (s ^ l • p l (fun _ => Potential.inv y) +
        s ^ (l + 1) • p (l + 1) (fun _ => Potential.inv y) +
          s ^ (l + 2) • g (s, Potential.inv y)) := by
      rw [← smul_smul, ← smul_smul] at h1
      exact smul_right_injective Space hsne h1
    -- the sum of the coefficients
    have hsum : ∑ k ∈ Finset.range (l + 1 + 1), s ^ k • b k =
        ‖x‖⁻¹ • (∑ k ∈ Finset.range (l + 2), s ^ k • p' k (fun _ => Potential.inv x)) -
          (s ^ l • mpole p l x + s ^ (l + 1) • (mpole p (l + 1) x + D)) := by
      have he1 : ∑ k ∈ Finset.range (l + 2), s ^ k • e k =
          s ^ l • mpole p l x + s ^ (l + 1) • (mpole p (l + 1) x + D) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
          have hk' := Finset.mem_range.mp hk
          simp [he, show k ≠ l by omega, show k ≠ l + 1 by omega])]
        simp [he]
      simp only [hb, smul_sub, Finset.sum_sub_distrib, he1, Finset.smul_sum, mpole,
        smul_comm _ ‖x‖⁻¹]
    have hW : s ^ (l + 1) • W s = s ^ l • (mpole p l y - mpole p l x) - s ^ (l + 1) • D +
        s ^ (l + 1) • (mpole p (l + 1) y - mpole p (l + 1) x) + s ^ (l + 2) • G s := by
      have hk : s ^ (l + 1) * s⁻¹ = s ^ l := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hsne, mul_one]
      simp only [hWdef, smul_add, smul_sub, smul_smul, hk]
      rw [← hy]
      module
    rw [← smul_right_inj (pow_ne_zero (l + 1) hsne), smul_smul,
      mul_inv_cancel₀ (pow_ne_zero (l + 1) hsne), one_smul, hW, hsum]
    simp only [hGdef, mpole, ← hy]
    linear_combination (norm := module) h2
  have hb0 := coeff_zero_of_tendsto (l + 1) b (hlim.congr' (hnear.mono fun s hs => hs.symm))
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · have := hb0 k (by omega)
    simpa [hb, he, show k ≠ l by omega, show k ≠ l + 1 by omega] using this
  · have := hb0 l (by omega)
    simpa [hb, he, sub_eq_zero] using this
  · have := hb0 (l + 1) le_rfl
    simpa [hb, he, sub_eq_zero] using this

/-! ## The derivative of a multipole field along a translation -/

/-- **The directional derivative of `V(H)`** in the direction `c`, as a homogeneous gradient. -/
theorem hgrad_dir (L : ℕ) (c : Fin 3 → ℝ) (H : Poly) (i : Fin 3) :
    ∑ k, C (c k) * NullCone.hgrad (2 * L + 3) (NullCone.hgrad (2 * L + 1) H i) k =
      NullCone.hgrad (2 * (L + 1) + 1) (transR L c H) i := by
  have h01 := pderiv_comm (0 : Fin 3) 1 H
  have h02 := pderiv_comm (0 : Fin 3) 2 H
  have h12 := pderiv_comm (1 : Fin 3) 2 H
  fin_cases i <;>
    simp [NullCone.hgrad, NullCone.grad, NullCone.Xv, transR, NullCone.Sp, Fin.sum_univ_three,
      pderiv_X, Pi.single_apply, pderiv_normSq, h01, h02, h12, map_natCast, map_add, map_mul,
      map_ofNat, map_one] <;>
    ring

/-- **The derivative of `Bf L H` along a translation** is `Bf (L+1)` of the translation
polynomial. -/
theorem hasDerivAt_Bf (L : ℕ) (H : Poly) (c : Space) {x : Space} (hx : x ≠ 0) :
    HasDerivAt (fun s : ℝ => Bf L H (x + s • c)) (Bf (L + 1) (transR L (WithLp.ofLp c) H) x) 0 := by
  set V := NullCone.hgrad (2 * L + 1) H with hV
  have hline : HasDerivAt (fun s : ℝ => x + s • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add x
  have hcomp : ∀ i : Fin 3, HasDerivAt
      (fun s : ℝ => ‖x + s • c‖ ^ (-((2 * L + 3 : ℕ) : ℝ)) * eval (x + s • c) (V i))
      (‖x‖ ^ (-((2 * L + 3 : ℕ) : ℝ) - 2) *
        eval x (∑ k, C (c k) * NullCone.hgrad (2 * L + 3) (V i) k)) 0 := by
    intro i
    have hf := (NullCone.hasGradientAt_normPow_mul (2 * L + 3) (V i) hx).hasFDerivAt
    have h := hf.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine h.congr_deriv ?_
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hfun : (fun s : ℝ => Bf L H (x + s • c)) = fun s =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
        (fun i => ‖x + s • c‖ ^ (-((2 * L + 3 : ℕ) : ℝ)) *
          eval (WithLp.ofLp (x + s • c)) (V i)) := by
    funext s
    ext i
    simp [Bf, ← NullCone.hgrad_H, hV]
  rw [hfun]
  refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_pi.mpr hcomp)).congr_deriv ?_
  ext i
  simp only [Bf, ← NullCone.hgrad_H, PiLp.smul_apply, NullCone.evv_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply, hV]
  rw [hgrad_dir]
  congr 2
  push_cast
  ring

/-! ## Rotating and translating a field -/

theorem inv_map (ρ : Space ≃ₗᵢ[ℝ] Space) (y : Space) :
    Potential.inv (ρ y) = ρ (Potential.inv y) := by
  rw [inv_eq_inv_sq, inv_eq_inv_sq, LinearIsometryEquiv.norm_map, map_smul]

/-- **Rotating a power series.** -/
theorem conj_series {u : Space → Space} {p : FormalMultilinearSeries ℝ Space Space}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall u p 0 r) (ρ : Space ≃ₗᵢ[ℝ] Space) :
    ∃ (p0 : FormalMultilinearSeries ℝ Space Space) (r0 : ℝ≥0∞),
      HasFPowerSeriesOnBall (fun y => ρ.symm (u (ρ y))) p0 0 r0 ∧
      ∀ (n : ℕ) (y : Space), p0 n (fun _ => y) = ρ.symm (p n (fun _ => ρ y)) := by
  set ρL : Space →L[ℝ] Space := (ρ.toContinuousLinearEquiv : Space →L[ℝ] Space)
  set σL : Space →L[ℝ] Space := (ρ.symm.toContinuousLinearEquiv : Space →L[ℝ] Space)
  have hp' : HasFPowerSeriesOnBall u p (ρL 0) r := by simpa using hp
  have h1 := hp'.compContinuousLinearMap
  have h2 := σL.comp_hasFPowerSeriesOnBall h1
  refine ⟨_, _, h2, fun n y => ?_⟩
  simp [σL, ρL, ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.compContinuousLinearMap_apply]
  rfl

theorem mpole_conj {p p0 : FormalMultilinearSeries ℝ Space Space} (ρ : Space ≃ₗᵢ[ℝ] Space)
    (h : ∀ (n : ℕ) (y : Space), p0 n (fun _ => y) = ρ.symm (p n (fun _ => ρ y))) (n : ℕ)
    (y : Space) : mpole p0 n y = conjField ρ (mpole p n) y := by
  simp only [mpole, conjField, h, map_smul, inv_map, LinearIsometryEquiv.norm_map]

theorem field_conj {u : Space → Space} (ρ : Space ≃ₗᵢ[ℝ] Space) (z : Space) :
    ‖z‖⁻¹ • (fun y => ρ.symm (u (ρ y))) (Potential.inv z) =
      conjField ρ (fun z => ‖z‖⁻¹ • u (Potential.inv z)) z := by
  simp only [conjField, map_smul, inv_map, LinearIsometryEquiv.norm_map]

/-- **A multipole vanishing far out has vanishing coefficient.** -/
theorem diag_zero_of_mpole {p : FormalMultilinearSeries ℝ Space Space} {k : ℕ} {R : ℝ}
    (h : ∀ x : Space, R < ‖x‖ → mpole p k x = 0) (y : Space) : p k (fun _ => y) = 0 := by
  have hall : ∀ x : Space, x ≠ 0 → mpole p k x = 0 := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set t : ℝ := (|R| + 1) / ‖x‖ with ht
    have ht0 : 0 < t := by positivity
    have htx : R < ‖t • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht, div_mul_cancel₀ _ hnx.ne']
      linarith [le_abs_self R]
    have h1 := h (t • x) htx
    rw [show mpole p k = multipole (p k) from rfl, multipole_smul _ ht0] at h1
    exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero (pow_ne_zero _ ht0.ne'))
  have hne : ∀ y : Space, y ≠ 0 → p k (fun _ => y) = 0 := by
    intro y hy
    have hiy : Potential.inv y ≠ 0 := Potential.inv_apply_ne_zero hy
    have h1 := hall _ hiy
    rw [mpole, Potential.inv_inv_eq, Potential.norm_inv, inv_inv] at h1
    exact (smul_eq_zero.mp h1).resolve_left (norm_ne_zero_iff.mpr hy)
  rcases eq_or_ne y 0 with rfl | hy
  · set y1 : Space := EuclideanSpace.single 0 1
    have hy1 : y1 ≠ 0 := by simp [y1]
    have h0 := (p k).map_smul_univ (fun _ => (0 : ℝ)) (fun _ => y1)
    simp only [zero_smul] at h0
    rw [h0, hne y1 hy1, smul_zero]
  · exact hne y hy

theorem gradient_comp_add (f : Space → ℝ) (c x : Space) :
    gradient (fun y => f (y + c)) x = gradient f (x + c) := by
  simp only [gradient, fderiv_comp_add_right]

theorem along_comp_add (B : Space → Space) (f : Space → ℝ) (c x : Space) :
    along (fun y => B (y + c)) (fun y => f (y + c)) x = along B f (x + c) := by
  simp only [along, fderiv_comp_add_right]

/-- **Translation of the rank form.** -/
theorem rankForm_comp_add (B : Space → Space) (c x : Space) :
    rankForm (fun y => B (y + c)) x = rankForm B (x + c) := by
  have hq : qB (fun y => B (y + c)) = fun y => qB B (y + c) := rfl
  have hp : pB (fun y => B (y + c)) = fun y => pB B (y + c) := by
    funext y; rw [pB, hq, along_comp_add]; rfl
  have hw : wB (fun y => B (y + c)) = fun y => wB B (y + c) := by
    funext y; rw [wB, hp, along_comp_add]; rfl
  rw [rankForm, hq, hp, hw, gradient_comp_add, gradient_comp_add, gradient_comp_add]
  rfl

end PlasmaLean.Fields.PoleJet
