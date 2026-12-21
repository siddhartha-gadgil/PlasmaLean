/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.SectionRegion
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Section regions bounded by continuous radial graphs -/

public section
namespace PlasmaLean.Circular
open Set Filter Metric
open scoped Topology

/-- A positive bounded radius function on rays defines a compact section
region. Its frontier is exactly the radial graph, including when the norm
is the product norm. -/
theorem radial_graph {ρ : ℝ × ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (bounds : ∀ z, m ≤ ρ z ∧ ρ z ≤ M) (hc : ContinuousOn ρ {0}ᶜ)
    (scale : ∀ a : ℝ, 0 < a → ∀ z, z ≠ 0 → ρ (a • z) = ρ z) :
    SectionRegion {z | ‖z‖ ≤ ρ z} ∧ frontier {z | ‖z‖ ≤ ρ z} = {z | ‖z‖ = ρ z} := by
  let K := {z | ‖z‖ ≤ ρ z}
  have pos (z) : 0 < ρ z := hm.trans_le (bounds z).1
  have near : K ∈ 𝓝 (0:ℝ × ℝ) := by
    apply mem_of_superset (closedBall_mem_nhds _ hm)
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans (bounds z).1
  have inK : (0:ℝ × ℝ) ∈ K := mem_of_mem_nhds near
  have c (z) (hz : z ≠ 0) : ContinuousAt ρ z :=
    hc.continuousAt (isOpen_compl_singleton.mem_nhds hz)
  have cl : IsClosed K := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    have h := (c z (by rintro rfl; exact hz inK)).eventually_lt continuous_norm.continuousAt
      (lt_of_not_ge hz)
    exact h.mono fun _ hlt => not_le.mpr hlt
  have front : frontier K = {z | ‖z‖ = ρ z} := by
    rw [frontier,cl.closure_eq]
    ext z
    constructor
    · rintro ⟨hz,hnot⟩
      have hn : z ≠ 0 := by rintro rfl; exact hnot (mem_interior_iff_mem_nhds.mpr near)
      refine le_antisymm hz (le_of_not_gt fun hlt => hnot ?_)
      exact mem_interior_iff_mem_nhds.mpr
        ((continuous_norm.continuousAt.eventually_lt (c z hn) hlt).mono fun _ h => h.le)
    · intro hz
      change ‖z‖ = ρ z at hz
      refine ⟨hz.le,fun hi => ?_⟩
      have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ pos z)
      have t : Tendsto (fun a : ℝ => a • z) (𝓝[>] 1) (𝓝 z) := by
        simpa using ((continuous_id.smul continuous_const).continuousWithinAt
          (x := (1:ℝ)) (s := Ioi 1) (f := fun a : ℝ => a • z)).tendsto
      obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and
        (t.eventually (mem_interior_iff_mem_nhds.mp hi))).exists
      change 1 < a at ha
      change ‖a • z‖ ≤ ρ (a • z) at ha'
      have hp := zero_lt_one.trans ha
      rw [scale a hp z hn,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hz] at ha'
      exact (lt_mul_of_one_lt_left (pos z) ha).not_ge ha'
  have star : StarConvex ℝ 0 K := by
    rw [starConvex_zero_iff]
    intro z hz a ha h1
    rcases eq_or_ne z 0 with rfl|hn
    · simpa using inK
    rcases ha.eq_or_lt with rfl|hp
    · simpa using inK
    change ‖a • z‖ ≤ ρ (a • z)
    rw [scale a hp z hn,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
  have img : frontier K = (fun z => ρ z • z) '' sphere (0:ℝ × ℝ) 1 := by
    rw [front]
    ext z
    constructor
    · intro hz
      change ‖z‖ = ρ z at hz
      have hn : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ pos z)
      refine ⟨‖z‖⁻¹ • z,?_,?_⟩
      · rw [mem_sphere,dist_zero_right]
        exact norm_smul_inv_norm (𝕜 := ℝ) hn
      · dsimp only
        rw [scale _ (inv_pos.mpr (norm_pos_iff.mpr hn)) z hn,← hz]
        exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
    · rintro ⟨x,hx,rfl⟩
      rw [mem_sphere,dist_zero_right] at hx
      have hn : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
      change ‖ρ x • x‖ = ρ (ρ x • x)
      rw [scale _ (pos x) x hn,norm_smul,Real.norm_eq_abs,abs_of_pos (pos x),hx,mul_one]
  refine ⟨⟨?_,(star.isPathConnected inK).isConnected.isPreconnected,?_,near⟩,front⟩
  · apply (isCompact_closedBall (0:ℝ × ℝ) M).of_isClosed_subset cl
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    exact le_trans hz (bounds z).2
  · change IsPreconnected (frontier K)
    rw [img]
    have hd : 1 < Module.rank ℝ (ℝ × ℝ) := by
      apply Module.one_lt_rank_of_one_lt_finrank
      simp [Module.finrank_prod]
    apply (isPreconnected_sphere hd _ _).image
    refine (hc.mono ?_).smul continuousOn_id
    intro x hx
    rw [mem_sphere,dist_zero_right] at hx
    exact norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)

end PlasmaLean.Circular
