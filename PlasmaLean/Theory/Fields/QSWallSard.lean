/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSWall
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# No weak quasisymmetry with a flux constant on the boundary (paper, after Corollary [wall])

There is no weak quasisymmetry `(ξ, ψ)` on a bounded open `Ω ⊆ D` with connected complement in
which `ψ` is `C³` on `Ω`, continuous on `closure Ω`, constant `c₀` on `frontier Ω`, and not
identically `c₀`. Here this is proved from the pole test
(`VacuumField.eq_of_wall_boundary_of_poleTest`, default build). The unconditional
`VacuumField.eq_of_wall_boundary` is in the on-demand module `ExteriorRigidityFull`.

Suppose `ψ x₀ ≠ c₀` and let `U` be the component of `Ω` through `x₀`. A point of `closure U`
outside `U` lies on `frontier Ω` (`mem_frontier_of_mem_closure_component`), and `frontier U` is
nonempty since `U` is bounded. So `ψ (closure U)` is an interval containing `c₀` and `ψ x₀`, and
every value strictly between them is taken on `U`. By the Morse–Sard theorem for `ℝ³ → ℝ`
(TauCeti's `addHaar_image_criticalPoints_eq_zero`, which needs `C³` here), the critical values of
`ψ` on `U` are null. Hence some value `c` strictly between `c₀` and `ψ x₀` is regular. The level
set `{ψ = c} ∩ U` is closed, because its limit points outside `U` would lie on `frontier Ω` where
`ψ = c₀ ≠ c`, and it is bounded. Each component of `{x ∈ Ω | ψ x = c}` that meets `U` lies in
`U`, so it is compact and free of critical points (`exists_regular_compact_level`). This
contradicts Corollary [wall] (`VacuumField.not_wall_of_poleTest`).

The paper states the result for smooth `ψ`. Sard's theorem at its sharp regularity
`k ≥ dim − 1 + 1 = 3` needs only `C³`.
-/

open Set MeasureTheory Filter Metric Function
open scoped RealInnerProductSpace Gradient Topology

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.Wall

variable {Ω : Set Space} {ψ : Space → ℝ} {c₀ : ℝ} {x₀ : Space}

/-- A point of the closure of a component of an open set `Ω`, outside the component, lies on
the frontier of `Ω`. -/
theorem mem_frontier_of_mem_closure_component (hΩ : IsOpen Ω) {y : Space}
    (hy : y ∈ closure (connectedComponentIn Ω x₀)) (hy' : y ∉ connectedComponentIn Ω x₀) :
    y ∈ frontier Ω := by
  rw [hΩ.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset Ω x₀) hy, fun hyΩ => hy' ?_⟩
  obtain ⟨w, hwy, hwx⟩ := mem_closure_iff.mp hy _ hΩ.connectedComponentIn
    (mem_connectedComponentIn hyΩ)
  rw [connectedComponentIn_eq hwx, ← connectedComponentIn_eq hwy]
  exact mem_connectedComponentIn hyΩ

theorem gradient_ne_zero_of_surjective {x : Space} (h : Surjective (fderiv ℝ ψ x)) :
    gradient ψ x ≠ 0 := by
  intro h0
  have hf : fderiv ℝ ψ x = 0 := by
    have : fderiv ℝ ψ x = InnerProductSpace.toDual ℝ Space (gradient ψ x) := by
      simp [gradient]
    rw [this, h0, map_zero]
  obtain ⟨v, hv⟩ := h 1
  rw [hf] at hv
  simp at hv

/-- **A compact regular level component (Sard).** If `ψ` is `C³` on a bounded open `Ω`,
continuous on `closure Ω`, equal to `c₀` on `frontier Ω`, and `ψ x₀ ≠ c₀`, then some component of
a level set of `ψ` in `Ω` is compact and free of critical points. -/
theorem exists_regular_compact_level (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hψ : ContDiffOn ℝ 3 ψ Ω) (hcont : ContinuousOn ψ (closure Ω))
    (hbd : ∀ y ∈ frontier Ω, ψ y = c₀) (hx₀ : x₀ ∈ Ω) (hne : ψ x₀ ≠ c₀) :
    ∃ x₁ ∈ Ω, IsCompact (connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₁} x₁) ∧
      ∀ x ∈ connectedComponentIn {x | x ∈ Ω ∧ ψ x = ψ x₁} x₁, gradient ψ x ≠ 0 := by
  set U := connectedComponentIn Ω x₀ with hU
  have hUo : IsOpen U := hΩ.connectedComponentIn
  have hUΩ : U ⊆ Ω := connectedComponentIn_subset Ω x₀
  have hx₀U : x₀ ∈ U := mem_connectedComponentIn hx₀
  have hcU : ContinuousOn ψ (closure U) := hcont.mono (closure_mono hUΩ)
  have hedge : ∀ y ∈ closure U, y ∉ U → ψ y = c₀ := fun y hy hy' =>
    hbd y (mem_frontier_of_mem_closure_component hΩ hy hy')
  -- a point of the frontier of `U`
  have hUb : Bornology.IsBounded U := hΩb.subset hUΩ
  obtain ⟨z, hz⟩ : (frontier U).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨x₀, hx₀U⟩, fun h => NormedSpace.unbounded_univ ℝ Space ?_⟩
    rwa [← h]
  rw [hUo.frontier_eq] at hz
  have hψz : ψ z = c₀ := hedge z hz.1 hz.2
  -- the values strictly between `c₀` and `ψ x₀`
  have hab : min c₀ (ψ x₀) < max c₀ (ψ x₀) := min_lt_max.mpr (Ne.symm hne)
  have hc0 : ∀ c ∈ Ioo (min c₀ (ψ x₀)) (max c₀ (ψ x₀)), c ≠ c₀ := by
    intro c hc h
    rw [h] at hc
    rcases le_total c₀ (ψ x₀) with h' | h'
    · rw [min_eq_left h'] at hc; exact lt_irrefl _ hc.1
    · rw [max_eq_left h'] at hc; exact lt_irrefl _ hc.2
  have hint : Ioo (min c₀ (ψ x₀)) (max c₀ (ψ x₀)) ⊆ ψ '' U := by
    intro c hc
    have hpc : IsPreconnected (ψ '' closure U) :=
      (isPreconnected_connectedComponentIn.closure).image ψ hcU
    have hzc : c₀ ∈ ψ '' closure U := ⟨z, hz.1, hψz⟩
    have hxc : ψ x₀ ∈ ψ '' closure U := ⟨x₀, subset_closure hx₀U, rfl⟩
    have hIcc : Icc (min c₀ (ψ x₀)) (max c₀ (ψ x₀)) ⊆ ψ '' closure U := by
      rcases le_total c₀ (ψ x₀) with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hpc.Icc_subset hzc hxc
      · rw [min_eq_right h, max_eq_left h]; exact hpc.Icc_subset hxc hzc
    obtain ⟨y, hycl, rfl⟩ := hIcc (Ioo_subset_Icc_self hc)
    by_cases hyU : y ∈ U
    · exact ⟨y, hyU, rfl⟩
    · exact absurd (hedge y hycl hyU) (hc0 _ hc)
  -- Sard: a regular value strictly between `c₀` and `ψ x₀`
  have hsard := TauCeti.addHaar_image_criticalPoints_eq_zero volume (U := U) (f := ψ)
    (fun x hx => hψ.contDiffAt (hΩ.mem_nhds (hUΩ hx))) (by norm_num)
  obtain ⟨c, hcI, hcN⟩ : ∃ c ∈ Ioo (min c₀ (ψ x₀)) (max c₀ (ψ x₀)),
      c ∉ ψ '' (U ∩ {x | ¬ Surjective (fderiv ℝ ψ x)}) := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have h0 : volume (Ioo (min c₀ (ψ x₀)) (max c₀ (ψ x₀))) = 0 :=
      measure_mono_null (fun c hc => h c hc) hsard
    rw [Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0
  obtain ⟨x₁, hx₁U, hx₁c⟩ := hint hcI
  refine ⟨x₁, hUΩ hx₁U, ?_, ?_⟩ <;>
    set L := {x | x ∈ Ω ∧ ψ x = ψ x₁} with hL
  all_goals
    have hx₁L : x₁ ∈ L := ⟨hUΩ hx₁U, rfl⟩
    have hSU : connectedComponentIn L x₁ ⊆ U := by
      rw [hU, connectedComponentIn_eq hx₁U]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx₁L)
        ((connectedComponentIn_subset L x₁).trans fun x hx => hx.1)
  · -- compactness
    have hT : IsClosed (closure U ∩ ψ ⁻¹' {c}) :=
      hcU.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
    have hST : connectedComponentIn L x₁ ⊆ closure U ∩ ψ ⁻¹' {c} := by
      intro x hx
      refine ⟨subset_closure (hSU hx), ?_⟩
      have := (connectedComponentIn_subset L x₁ hx).2
      rw [mem_preimage, mem_singleton_iff, this, hx₁c]
    have hcl : closure (connectedComponentIn L x₁) ⊆ L := by
      intro y hy
      have hyT : y ∈ closure U ∩ ψ ⁻¹' {c} := closure_minimal hST hT hy
      have hψy : ψ y = c := hyT.2
      by_cases hyU : y ∈ U
      · exact ⟨hUΩ hyU, by rw [hψy, hx₁c]⟩
      · exact absurd (hψy ▸ hedge y hyT.1 hyU) (hc0 c hcI)
    have hsub : closure (connectedComponentIn L x₁) ⊆ connectedComponentIn L x₁ :=
      (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx₁L)) hcl
    exact isCompact_of_isClosed_isBounded (closure_subset_iff_isClosed.mp hsub)
      (hΩb.subset (hSU.trans hUΩ))
  · -- no critical points
    intro x hx
    have hxU := hSU hx
    have hxc : ψ x = c := by rw [(connectedComponentIn_subset L x₁ hx).2, hx₁c]
    refine gradient_ne_zero_of_surjective ?_
    by_contra hs
    exact hcN ⟨x, ⟨hxU, hs⟩, hxc⟩

end PlasmaLean.Fields.Wall

namespace PlasmaLean.Fields.PoleJet

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank PlasmaLean.Contract

/-- **No weak quasisymmetry with a flux constant on the boundary** (paper, the consequence of
Corollary [wall] obtained from Sard's theorem). Under the hypotheses of
`VacuumField.not_wall_of_poleTest`, if `ψ` is `C³` on `Ω`, continuous on `closure Ω` and equal
to `c₀` on `frontier Ω`, then `ψ = c₀` on `Ω`: there is no such solution with `ψ` nonconstant. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.eq_of_wall_boundary_of_poleTest (hP : PoleTest)
    {D Ω : Set Space} {B ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : IsPreconnected Ωᶜ) (hΩD : Ω ⊆ D)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hψ : ContDiffOn ℝ 3 ψ Ω)
    (hdiv : ∀ x ∈ Ω, divergence (fderiv ℝ ξ x) = 0)
    (hcross : ∀ x ∈ Ω, cross (B x) (ξ x) = -gradient ψ x)
    (hqs : ∀ x ∈ Ω, qsError B ξ x = 0) {c₀ : ℝ} (hcont : ContinuousOn ψ (closure Ω))
    (hbd : ∀ y ∈ frontier Ω, ψ y = c₀) :
    ∀ x ∈ Ω, ψ x = c₀ := by
  intro x₀ hx₀
  by_contra hne
  obtain ⟨x₁, hx₁, hS, hg⟩ :=
    Wall.exists_regular_compact_level hΩ hΩb hψ hcont hbd hx₀ hne
  exact hB.not_wall_of_poleTest hP hD hR hext hdec hΩ hΩb hΩc hΩD hξ (hψ.of_le (by norm_num))
    hdiv hcross hqs hx₁ hS hg

end PlasmaLean.Fields.PoleJet
