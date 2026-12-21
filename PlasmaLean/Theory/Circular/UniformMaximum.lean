/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Sequences

/-! # Strict local maxima from convergent families of directions -/

@[expose] public section
namespace PlasmaLean.Circular
open Topology Filter

/-- Control on every varying ray with a unit limiting direction implies a
strict local maximum. The family of directions need only converge at zero,
so a subsequence of counterexamples can be encoded on its set of radii. -/
theorem strict_max {A : (ℝ × ℝ) → ℝ}
    (h : ∀ (Z : ℝ → ℝ × ℝ) (v : ℝ × ℝ), ‖v‖ = 1 →
      Tendsto Z (𝓝[≠] 0) (𝓝 v) →
      ∀ᶠ e in 𝓝[≠] (0:ℝ), A (e • Z e) < A 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℝ × ℝ), A z < A 0 := by
  classical
  by_contra bad
  have hc : (0 : ℝ × ℝ) ∈ closure {z | ¬ A z < A 0 ∧ z ≠ 0} := by
    rw [mem_closure_iff_frequently]
    rw [eventually_nhdsWithin_iff] at bad
    exact (not_eventually.mp bad).mono fun z hz => (not_imp.mp hz).symm
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hc
  let v := fun n => ‖u n‖⁻¹ • u n
  have hv (n : ℕ) : v n ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hu n).2
  obtain ⟨x,hx,φ,hφ,hl⟩ := (isCompact_sphere _ _).tendsto_subseq hv
  rw [Metric.mem_sphere,dist_zero_right] at hx
  let r := fun n => ‖u (φ n)‖
  have hn (n : ℕ) : r n ≠ 0 := norm_ne_zero_iff.mpr (hu (φ n)).2
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using (ht.comp hφ.tendsto_atTop).norm
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hn⟩
  let Z := fun e => if he : e ∈ Set.range r then v (φ (Classical.choose he)) else x
  have hz : Tendsto Z (𝓝[≠] 0) (𝓝 x) := by
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually hs)
    have he : (r '' Set.Iio N)ᶜ ∈ 𝓝 (0:ℝ) := by
      apply ((Set.finite_Iio N).image r).isClosed.isOpen_compl.mem_nhds
      rintro ⟨n,_,hn'⟩
      exact hn n hn'
    filter_upwards [mem_nhdsWithin_of_mem_nhds he] with e he'
    change Z e ∈ s
    unfold Z
    split
    next hmem =>
      apply hN
      by_contra! hlt
      exact he' ⟨_,hlt,Classical.choose_spec hmem⟩
    next => exact mem_of_mem_nhds hs
  obtain ⟨n,hbad⟩ := (hr'.eventually (h Z x hx hz)).exists
  have he : r n ∈ Set.range r := ⟨n,rfl⟩
  change A (r n • Z (r n)) < A 0 at hbad
  let m := Classical.choose he
  rw [show Z (r n) = v (φ m) from dite_eq_left he,
    ← show r m = r n from Classical.choose_spec he] at hbad
  have eq : r m • v (φ m) = u (φ m) := smul_inv_smul₀ (hn m) _
  rw [eq] at hbad
  exact (hu (φ m)).1 hbad

end PlasmaLean.Circular
