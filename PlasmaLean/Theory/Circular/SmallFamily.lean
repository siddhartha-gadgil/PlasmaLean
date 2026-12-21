/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.CompactBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smallness in finite differentiability norms on compact launch sets -/

@[expose] public section
namespace PlasmaLean.Circular
open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restricting an ambient derivative to the slice of constant first coordinate
does not increase its operator norm. -/
theorem slice_bound {f : ℝ × E → F} {s : ℝ} {x : E} {j : ℕ}
    (h : ContDiffAt ℝ j f (s,x)) :
    ‖iteratedFDeriv ℝ j (fun y => f (s,y)) x‖ ≤ ‖iteratedFDeriv ℝ j f (s,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let g := fun p : ℝ × E => f ((s,0)+p)
  have hg : ContDiffAt ℝ j g (L x) := by
    have ht : ContDiffAt ℝ j f ((s,0)+L x) := by simpa [L] using h
    exact ht.comp (f := fun p => ((s,0):ℝ × E)+p) _ (by fun_prop)
  obtain ⟨U,hu,hg'⟩ := hg.contDiffOn le_rfl (by simp)
  have hx := mem_interior_iff_mem_nhds.mpr hu
  have ho : IsOpen (L ⁻¹' interior U) := isOpen_interior.preimage L.continuous
  have eq := L.iteratedFDerivWithin_comp_right (hg'.mono interior_subset)
    isOpen_interior.uniqueDiffOn ho.uniqueDiffOn hx (i := j) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn
    (hg.comp x L.contDiff.contDiffAt) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_interior.uniqueDiffOn hg hx] at eq
  have he : (fun y => f (s,y)) = g ∘ L := by ext; simp [g,L]
  rw [he,eq]
  have hh : iteratedFDeriv ℝ j g (L x) = iteratedFDeriv ℝ j f (s,x) := by
    unfold g
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  rw [hh]
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro m
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simpa [L,Prod.norm_def] using
    (iteratedFDeriv ℝ j f (s,x)).le_opNorm (fun i => L (m i))

/-- Scaling a jointly smooth family by its real parameter makes every spatial
derivative through order n uniformly small over a compact set. -/
theorem small_family {f : ℝ × E → F} {S : Set E}
    (n : ℕ) (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ n f (0,x)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ S, ContDiffAt ℝ n (fun y => s • f (s,y)) x ∧
      ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j (fun y => s • f (s,y)) x‖ < ε := by
  obtain ⟨δ,C,hδ,_,hb⟩ := compact_bounds (P := fun _ => True) n hs hf
    (fun _ _ => Eventually.of_forall fun _ => trivial)
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖ * C < ε :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using he))
  filter_upwards [ev,Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hsmall h x hx
  obtain ⟨_,cf,bd⟩ := hb (s,x) ⟨h,hx⟩
  have c : ContDiffAt ℝ n (fun y => f (s,y)) x :=
    cf.comp (f := fun y => (s,y)) x (by fun_prop)
  refine ⟨contDiffAt_const.smul c,?_⟩
  intro j hj
  have hle : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  rw [iteratedFDeriv_const_smul_apply' (c.of_le hle),norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((slice_bound (cf.of_le hle)).trans (bd j hj)) (norm_nonneg _)) hsmall

end PlasmaLean.Circular
