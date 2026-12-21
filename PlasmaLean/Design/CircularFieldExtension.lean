/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Kernel.Equilibrium
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening

/-! # An ambient field for the Lorentz equation on a compact cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz
open Set Filter Metric Topology

/-- A smooth cutoff preserves the field and all its local properties near K.
The artificial extension is only used to continue the particle dynamics. -/
theorem field_extension {B : Vec3 → Vec3} {K U : Set Vec3}
    (hk : IsCompact K) (hu : IsOpen U) (sub : K ⊆ U) (hb : ContDiffOn ℝ 1 B U) :
    ∃ F : Vec3 → Vec3, ContDiff ℝ 1 F ∧ (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] B := by
  obtain ⟨δ,pδ,hδ⟩ := hk.exists_cthickening_subset_open hu sub
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) K)
  have zero (x : Vec3) (hx : x ∉ cthickening δ K) : (χ • B) x = 0 := by
    have hχ : χ x = 0 := by
      by_contra h
      exact hx (thickening_subset_cthickening δ K (supp ▸ (show x ∈ Function.support χ from h)))
    simp [hχ]
  have reg : ContDiff ℝ 1 (χ • B) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact (show ContDiff ℝ 1 χ by simpa using smooth).contDiffAt.smul
        (hb.contDiffAt (hu.mem_nhds hx))
    · apply (contDiffAt_const (c := (0:Vec3))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds
        (show x ∈ (cthickening δ K)ᶜ from fun h => hx (hδ h))] with y hy
      exact zero y hy
  refine ⟨χ • B,reg,?_,?_⟩
  · obtain ⟨M,hM⟩ := (hk.cthickening (r := δ)).exists_bound_of_continuousOn
      reg.continuous.continuousOn
    refine ⟨max M 0,fun x => ?_⟩
    by_cases hx : x ∈ cthickening δ K
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [zero x hx,norm_zero]
      exact le_max_right _ _
  · intro x hx
    have h : x ∈ thickening (δ/2) K :=
      mem_thickening_iff.mpr ⟨x,hx,by simpa using half_pos pδ⟩
    filter_upwards [isOpen_thickening.mem_nhds h] with y hy
    simp [(one y).mp (thickening_subset_cthickening _ _ hy)]

end PlasmaLean.Circular.Lorentz
