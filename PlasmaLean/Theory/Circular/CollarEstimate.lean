/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Profiles

/-! # Uniform tails for normalized action differences at moving mirrors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Clipped
open Real Set MeasureTheory Filter Topology

private theorem normalized {a b δ e M K C : ℝ} {j : ℕ} {L N G H : ℝ → ℝ}
    (ha : |a-b| ≤ δ) (hc : 0 < C) (hm : 0 ≤ M) (hk : 0 ≤ K) (he : e ≠ 0)
    (hi : IntervalIntegrable (fun t => N t * √(H t) - L t * √(G t)) volume (b-δ) (b+δ))
    (h : ∀ t ∈ Icc (b-δ) (b+δ), C * |t-a| ≤ |G t| ∧ |L t| ≤ M ∧
      √(H t) ≤ M ∧ |N t-L t| ≤ K * |e^j| ∧ |H t-G t| ≤ K * |e^j|) :
    (∫ t in b-δ..b+δ, |(N t * √(H t) - L t * √(G t)) / e^j|) ≤
      M * K * (2 * δ + 4 * √δ / √C) := by
  simp_rw [abs_div]
  rw [intervalIntegral.integral_div, div_le_iff₀ (abs_pos.mpr (pow_ne_zero j he))]
  exact (mirror_tail ha hc hm (by positivity : 0 ≤ K * |e^j|) hi h).trans
    (le_of_eq (by ring))

private theorem small_width {M K C ε r θ : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (ht : θ ∈ Ioo 0 π) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < r ∧ δ < π-θ ∧
      M * K * (2*δ + 4 * √δ / √C) < ε := by
  have hc : Continuous (fun δ : ℝ => M * K * (2*δ + 4 * √δ / √C)) := by fun_prop
  have hs := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds
    (show M * K * (2*0 + 4 * √0 / √C) < ε by simpa using hε))
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (sub_pos.mpr ht.2),
    hs.filter_mono nhdsWithin_le_nhds] with x hx hy hz
  exact ⟨hx.1,hx.2,hy.2,hz⟩

/-- Each normalized action difference has arbitrarily small mass on both
mirror collars, uniformly for sufficiently small nonzero perturbations.
The launch threshold may depend on the chosen collar width. -/
theorem Profiles.tails {θ : ℝ} {j : ℕ} {L N G H : ℝ → ℝ → ℝ}
    {dL dG : ℝ → ℝ} {M K : ℝ} (h : Profiles θ j L N G H dL dG M K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ e in 𝓝[≠] (0:ℝ),
      ∀ b ∈ ({-θ,θ} : Set ℝ),
      (∫ t in b-δ..b+δ, |(N e t * √(H e t) - L e t * √(G e t)) / e^j|) ≤ ε := by
  let S := fun e t => 2-cos θ-G e t
  obtain ⟨r,C,hr,hC,hgap⟩ := gap_bound (S := S) h.ht (by
    intro δ hδ
    filter_upwards [h.near δ hδ] with e he t ht
    obtain ⟨hv,d,hd,hclose⟩ := he t ht
    refine ⟨?_, -d, hd.const_sub (2-cos θ), ?_⟩
    · rwa [show S e t - (2-cos t) = -(G e t - (cos t - cos θ)) by unfold S; ring, abs_neg]
    · rwa [show -d - sin t = -(d + sin t) by ring, abs_neg])
  intro ε hε
  filter_upwards [small_width (M := M) (K := K) (C := C) hε hr h.ht] with δ hδ
  filter_upwards [(hgap δ hδ.1).filter_mono nhdsWithin_le_nhds, h.reg,
    self_mem_nhdsWithin] with e he hreg hn
  obtain ⟨a₁,a₂,ha₁,ha₂,hg⟩ := he
  obtain ⟨hl,hN,hG,hH,hbound⟩ := hreg
  have sharp (t : ℝ) : 2-cos θ - S e t = G e t := by unfold S; ring
  intro b hb
  have hb' : -θ ≤ b ∧ b ≤ θ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl <;> constructor <;> linarith [h.ht.1]
  have incl : Icc (b-δ) (b+δ) ⊆ Icc (-π) π := Icc_subset_Icc
    (by linarith [hb'.1,hδ.2.2.1]) (by linarith [hb'.2,hδ.2.2.1])
  have hi : IntervalIntegrable (fun t => N e t * √(H e t) - L e t * √(G e t))
      volume (b-δ) (b+δ) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [hδ.1] : b-δ ≤ b+δ)]
    exact ((hN.mul hH.sqrt).sub (hl.mul hG.sqrt)).mono incl
  have root : ∃ a : ℝ, |a-b| ≤ δ ∧
      ∀ t ∈ Icc (b-δ) (b+δ), C * |t-a| ≤ |G e t| := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with hb|hb
    · subst b
      refine ⟨a₁,by simpa using ha₁.le,?_⟩
      intro t ht
      rw [← sharp t]
      exact (hg t (incl ht)).1 (abs_le.mpr ⟨by linarith [ht.1,hδ.2.1],
        by linarith [ht.2,hδ.2.1]⟩)
    · subst b
      refine ⟨a₂,ha₂.le,?_⟩
      intro t ht
      rw [← sharp t]
      exact (hg t (incl ht)).2 (abs_le.mpr ⟨by linarith [ht.1,hδ.2.1],
        by linarith [ht.2,hδ.2.1]⟩)
  obtain ⟨a,ha,hga⟩ := root
  exact (normalized (j := j) (e := e) ha hC h.hm h.hk hn hi
    (fun t ht => ⟨hga t ht,hbound t (incl ht)⟩)).trans hδ.2.2.2.le

end PlasmaLean.Circular.Clipped
