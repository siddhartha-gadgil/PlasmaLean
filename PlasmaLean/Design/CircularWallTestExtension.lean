/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClearance

/-! # Compactly supported extension of a locally smooth test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist






open Filter Topology


open Metric
open scoped Manifold

theorem test_extension {D : Set Space} (cp : IsCompact D) (f : Space → ℝ)
    (loc : ∀ x ∈ D, ∃ g : Space → ℝ, ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝[D] x, g y = f y) :
    ∃ ψ : Space → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ EqOn ψ f D := by
  classical
  let t := fun x => if x ∈ D then {f x} else if x ∈ thickening 1 D then univ else ({0} : Set ℝ)
  have cv (x) : Convex ℝ (t x) := by
    unfold t
    split_ifs <;> first | exact convex_singleton _ | exact convex_univ
  have patch (x) : ∃ U ∈ 𝓝 x, ∃ g : Space → ℝ, ContDiffOn ℝ 1 g U ∧ ∀ y ∈ U, g y ∈ t y := by
    by_cases hx : x ∈ D
    · obtain ⟨g,c,e⟩ := loc x hx
      have m : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y ∧ g y ∈ t y := by
        filter_upwards [c.eventually (by simp),eventually_nhdsWithin_iff.mp e,
          isOpen_thickening.mem_nhds (self_subset_thickening one_pos D hx)] with y cy ey hy
        refine ⟨cy,?_⟩
        by_cases h : y ∈ D
        · simp [t,h,ey h]
        · simp [t,h,hy]
      exact ⟨_,m,g,fun y hy => hy.1.contDiffWithinAt,fun y hy => hy.2⟩
    · refine ⟨Dᶜ,cp.isClosed.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,?_⟩
      intro y hy
      simp only [t,ite_eq_right (show y ∉ D from hy)]
      split <;> simp
  obtain ⟨ψ,h⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n := 1) cv
    (fun x => by
      obtain ⟨U,hu,g,c,m⟩ := patch x
      exact ⟨U,hu,g,c.contMDiffOn,m⟩)
  refine ⟨ψ,contMDiff_iff_contDiff.mp ψ.contMDiff,?_,?_⟩
  · have sub : Function.support ψ ⊆ cthickening 1 D := by
      intro x hx
      by_contra no
      have u : x ∉ thickening 1 D := fun e => no (thickening_subset_cthickening 1 D e)
      have v : x ∉ D := fun e => u (self_subset_thickening one_pos D e)
      exact hx (by simpa [t,u,v] using h x)
    exact (cp.cthickening (r := 1)).of_isClosed_subset isClosed_closure
      (closure_minimal sub isClosed_cthickening)
  · intro x hx
    simpa [t,hx] using h x

end Persist

end PlasmaLean.Circular.Construction.Flow
