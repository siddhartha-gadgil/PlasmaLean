/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
public import TauCeti.Analysis.InnerProductSpace.NormPow
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-!
# Basic potential theory in ℝ³: removable singularities

Part of Q-40 (N-219): the expansion of an exterior harmonic potential at infinity needs the Kelvin
transform and the removability of an isolated singularity. This module proves the second.

* `harmonicAt_inv_norm`: `y ↦ ‖y‖⁻¹` is harmonic off the origin of ℝ³ (from TauCeti's
  `harmonicAt_norm_rpow_two_sub_finrank`).
* `harmonicOnNhd_ball_of_punctured` (**removable singularity**): a function harmonic on the
  punctured unit ball of ℝ³ and continuous on the closed unit ball is harmonic on the whole ball.
  Proof: let `u` solve the Dirichlet problem with the same boundary values (TauCeti's
  `exists_harmonicOnNhd_ball_continuousOn_closedBall_eq`); on each annulus `δ ≤ ‖y‖ ≤ 1` the
  comparison principle (`TauCeti.le_of_laplacian_le_of_le_frontier`) bounds `±(v − u)` by the
  harmonic barrier `ε (‖y‖⁻¹ − 1)`; letting `ε → 0` gives `v = u` off the origin, and continuity
  gives `v = u` at the origin.
* `harmonicOnNhd_ball_of_punctured_radius`: the same on the ball of any radius (TauCeti's
  dilation invariance).
-/

open Set Metric InnerProductSpace Filter Topology
open scoped Laplacian

@[expose] public section
noncomputable section

namespace PlasmaLean.Potential

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `‖y‖⁻¹` is harmonic away from the origin of ℝ³. -/
theorem harmonicAt_inv_norm {y : E3} (hy : y ≠ 0) :
    HarmonicAt (fun z : E3 => ‖z‖ ^ (-1 : ℝ)) y := by
  have h := TauCeti.harmonicAt_norm_rpow_two_sub_finrank (E := E3) hy
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h
  exact h

private theorem laplacian_eq_zero {f : E3 → ℝ} {x : E3} (hf : HarmonicAt f x) : Δ f x = 0 :=
  hf.2.eq_of_nhds

/-- The interior of the annulus `{δ ≤ ‖y‖ ≤ 1}` lies in the open annulus. -/
private theorem interior_annulus_subset {δ : ℝ} (hδ : 0 < δ) :
    interior (closedBall (0 : E3) 1 ∩ {y | δ ≤ ‖y‖}) ⊆ {y | δ < ‖y‖ ∧ ‖y‖ < 1} := by
  intro y hy
  rw [interior_inter] at hy
  obtain ⟨h1, h2⟩ := hy
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h1
  have hc : {y : E3 | δ ≤ ‖y‖} = (ball (0 : E3) δ)ᶜ := by
    ext z; simp [not_lt]
  rw [hc, interior_compl, closure_ball _ hδ.ne'] at h2
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h2
  exact ⟨h2, h1⟩

/-- One-sided bound: if `w` is harmonic on the punctured unit ball, continuous on the closed ball,
nonpositive on the unit sphere and bounded above by `M`, then `w ≤ 0` off the origin. -/
private theorem nonpos_of_punctured {w : E3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : HarmonicOnNhd w (ball 0 1 \ {0})) (hc : ContinuousOn w (closedBall 0 1))
    (hbd : ∀ y ∈ closedBall (0 : E3) 1, w y ≤ M) (hsph : ∀ y : E3, ‖y‖ = 1 → w y ≤ 0)
    {y : E3} (hy : y ∈ ball (0 : E3) 1) (hy0 : y ≠ 0) : w y ≤ 0 := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  -- for every `ε > 0`, `w y ≤ ε (‖y‖⁻¹ − 1)`
  have key : ∀ ε > 0, w y ≤ ε * (‖y‖ ^ (-1 : ℝ) - 1) := by
    intro ε hε
    set δ : ℝ := min (‖y‖ / 2) (ε / (M + ε)) with hδdef
    have hMε : 0 < M + ε := by linarith
    have hδpos : 0 < δ := lt_min (by linarith) (div_pos hε hMε)
    have hδy : δ < ‖y‖ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ1 : δ ≤ ε / (M + ε) := min_le_right _ _
    set K : Set E3 := closedBall (0 : E3) 1 ∩ {z | δ ≤ ‖z‖} with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
    set b : E3 → ℝ := fun z => ε * (‖z‖ ^ (-1 : ℝ) - 1) with hb
    have hint := interior_annulus_subset hδpos
    have hne : ∀ z ∈ K, z ≠ 0 := fun z hz h0 => by
      have h2 : δ ≤ ‖z‖ := hz.2
      rw [h0, norm_zero] at h2; linarith
    have hbharm : ∀ z, z ≠ 0 → HarmonicAt b z := fun z hz => by
      have h := (harmonicAt_inv_norm hz).sub (harmonicAt_const (1 : ℝ))
      have h' := h.const_smul (c := ε)
      convert h' using 1
    have hbcont : ContinuousOn b K := fun z hz =>
      (hbharm z (hne z hz)).1.continuousAt.continuousWithinAt
    have hwcont : ContinuousOn w K := hc.mono inter_subset_left
    have hwint : ∀ ⦃z⦄, z ∈ interior K → HarmonicAt w z := fun z hz => by
      obtain ⟨h1, h2⟩ := hint hz
      refine hw z ⟨mem_ball_zero_iff.mpr h2, ?_⟩
      intro h0; rw [mem_singleton_iff] at h0; rw [h0, norm_zero] at h1; linarith
    have hbint : ∀ ⦃z⦄, z ∈ interior K → HarmonicAt b z := fun z hz => by
      obtain ⟨h1, _⟩ := hint hz
      exact hbharm z (fun h0 => by rw [h0, norm_zero] at h1; linarith)
    have hle := TauCeti.le_of_laplacian_le_of_le_frontier hKc hwcont hbcont
      (fun z hz => (hwint hz).1) (fun z hz => (hbint hz).1)
      (fun z hz => by rw [laplacian_eq_zero (hwint hz), laplacian_eq_zero (hbint hz)])
      (fun z hz => by
        have hzK : z ∈ K := hKc.isClosed.frontier_subset hz
        have hzni : z ∉ interior K := hz.2
        have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzK.1
        have hzδ : δ ≤ ‖z‖ := hzK.2
        by_cases heq : ‖z‖ = 1
        · have := hsph z heq
          simp only [hb, heq, Real.one_rpow, sub_self, mul_zero]
          exact this
        · -- then `‖z‖ = δ`: otherwise `z` would lie in the open annulus, an open subset of `K`
          have hzδ' : ‖z‖ = δ := by
            by_contra hne'
            have hlt1 : ‖z‖ < 1 := lt_of_le_of_ne hz1 heq
            have hltδ : δ < ‖z‖ := lt_of_le_of_ne hzδ (Ne.symm hne')
            apply hzni
            have hopen : IsOpen {x : E3 | δ < ‖x‖ ∧ ‖x‖ < 1} :=
              (isOpen_lt continuous_const continuous_norm).inter
                (isOpen_lt continuous_norm continuous_const)
            exact interior_maximal (s := K)
              (fun x (hx : x ∈ {x : E3 | δ < ‖x‖ ∧ ‖x‖ < 1}) =>
                ⟨mem_closedBall_zero_iff.mpr hx.2.le, hx.1.le⟩)
              hopen (show z ∈ {x : E3 | δ < ‖x‖ ∧ ‖x‖ < 1} from ⟨hltδ, hlt1⟩)
          have hwz := hbd z hzK.1
          simp only [hb, hzδ']
          -- `M ≤ ε (δ⁻¹ − 1)` because `δ ≤ ε / (M + ε)`
          have hδinv : (M + ε) / ε ≤ δ ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            rw [div_le_iff₀ hε] at *
            have := (le_div_iff₀ hMε).mp hδ1
            rw [inv_mul_eq_div, le_div_iff₀ hδpos]
            nlinarith
          have : M ≤ ε * (δ ^ (-1 : ℝ) - 1) := by
            have h2 : (M + ε) / ε * ε = M + ε := div_mul_cancel₀ _ hε.ne'
            nlinarith
          linarith)
    exact hle ⟨mem_closedBall_zero_iff.mpr hy1.le, hδy.le⟩
  -- let `ε → 0`
  have hC : 0 ≤ ‖y‖ ^ (-1 : ℝ) - 1 := by
    rw [Real.rpow_neg_one, sub_nonneg]
    exact one_le_inv₀ hny |>.mpr hy1.le
  by_contra hpos'
  have hpos : 0 < w y := not_le.mp hpos'
  have hε : 0 < w y / (‖y‖ ^ (-1 : ℝ) - 1 + 1) := div_pos hpos (by linarith)
  have := key _ hε
  have hden : 0 < ‖y‖ ^ (-1 : ℝ) - 1 + 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at this
  nlinarith

/-- **Removable singularity in ℝ³.** A function harmonic on the punctured unit ball and continuous
on the closed unit ball is harmonic on the whole open unit ball. -/
theorem harmonicOnNhd_ball_of_punctured {v : E3 → ℝ}
    (hv : HarmonicOnNhd v (ball 0 1 \ {0})) (hc : ContinuousOn v (closedBall 0 1)) :
    HarmonicOnNhd v (ball 0 1) := by
  -- the Dirichlet solution with the boundary values of `v`
  set g : sphere (0 : E3) 1 → ℝ := fun z => v z with hg
  have hgc : Continuous g :=
    hc.comp_continuous continuous_subtypeVal fun z => sphere_subset_closedBall z.property
  obtain ⟨u, hu, huc, hub, -⟩ := TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hgc
  set w : E3 → ℝ := fun y => v y - u y with hw
  have hwc : ContinuousOn w (closedBall 0 1) := hc.sub huc
  have hwh : HarmonicOnNhd w (ball 0 1 \ {0}) := fun y hy => (hv y hy).sub (hu y hy.1)
  have hsph : ∀ y : E3, ‖y‖ = 1 → w y = 0 := fun y hy => by
    have := hub ⟨y, mem_sphere_zero_iff_norm.mpr hy⟩
    simp only [hw, sub_eq_zero]
    exact this.symm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn hwc
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hup : ∀ y ∈ closedBall (0 : E3) 1, w y ≤ |M| := fun y hy =>
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM y hy).trans (le_abs_self M))
  have hlo : ∀ y ∈ closedBall (0 : E3) 1, -w y ≤ |M| := fun y hy =>
    (neg_le_abs _).trans ((Real.norm_eq_abs _ ▸ hM y hy).trans (le_abs_self M))
  -- `w = 0` on the punctured ball
  have hw0 : ∀ y ∈ ball (0 : E3) 1, y ≠ 0 → w y = 0 := by
    intro y hy hy0
    have h1 := nonpos_of_punctured hM0 hwh hwc hup (fun z hz => (hsph z hz).le) hy hy0
    have h2 := nonpos_of_punctured (w := fun z => -w z) hM0 (fun z hz => (hwh z hz).neg)
      hwc.neg hlo (fun z hz => by simp [hsph z hz]) hy hy0
    linarith
  -- hence `v = u` on the ball, including the origin by continuity
  have hvu : EqOn v u (ball 0 1) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      have hcv : ContinuousAt v 0 := hc.continuousAt (closedBall_mem_nhds 0 one_pos)
      have hcu : ContinuousAt u 0 := huc.continuousAt (closedBall_mem_nhds 0 one_pos)
      have hev : v =ᶠ[𝓝[≠] (0 : E3)] u := by
        have : ball (0 : E3) 1 ∈ 𝓝[≠] (0 : E3) :=
          mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)
        filter_upwards [this, self_mem_nhdsWithin] with z hz hz0
        have := hw0 z hz hz0
        simp only [hw, sub_eq_zero] at this
        exact this
      exact tendsto_nhds_unique (hcv.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcu.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
    · have := hw0 y hy hy0
      simp only [hw, sub_eq_zero] at this
      exact this
  intro y hy
  have hev : v =ᶠ[𝓝 y] u := Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hvu
  exact (harmonicAt_congr_nhds hev).2 (hu y hy)

/-- **Removable singularity, any radius.** A function harmonic on the punctured ball of radius
`r` and continuous on the closed ball is harmonic on the open ball (by dilation). -/
theorem harmonicOnNhd_ball_of_punctured_radius {v : E3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hv : HarmonicOnNhd v (ball 0 r \ {0})) (hc : ContinuousOn v (closedBall 0 r)) :
    HarmonicOnNhd v (ball 0 r) := by
  have hr0 : r ≠ 0 := hr.ne'
  set w : E3 → ℝ := fun z => v (0 + r • z) with hw
  have hmem : ∀ z : E3, ‖0 + r • z‖ = r * ‖z‖ := fun z => by
    rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le]
  have hwh : HarmonicOnNhd w (ball 0 1 \ {0}) := by
    intro z hz
    refine (TauCeti.harmonicAt_comp_const_add_smul_iff 0 hr0).2 (hv _ ⟨?_, ?_⟩)
    · rw [mem_ball_zero_iff, hmem]
      have := mem_ball_zero_iff.mp hz.1
      nlinarith
    · exact fun h => hz.2 (by simpa [hr0] using h)
  have hwc : ContinuousOn w (closedBall 0 1) := by
    refine hc.comp (by fun_prop : Continuous fun z : E3 => 0 + r • z).continuousOn ?_
    intro z hz
    rw [mem_closedBall_zero_iff, hmem]
    have := mem_closedBall_zero_iff.mp hz
    nlinarith
  have hW := harmonicOnNhd_ball_of_punctured hwh hwc
  intro y hy
  have hz : r⁻¹ • y ∈ ball (0 : E3) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have := mem_ball_zero_iff.mp hy
    rw [inv_mul_lt_iff₀ hr]
    linarith
  have := (TauCeti.harmonicAt_comp_const_add_smul_iff 0 hr0).1 (hW _ hz)
  rwa [zero_add, smul_inv_smul₀ hr0] at this

end PlasmaLean.Potential
