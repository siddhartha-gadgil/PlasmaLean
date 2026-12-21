/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularInward
public import PlasmaLean.Design.CircularFlatten
public import PlasmaLean.Design.CircularBothSides

/-! # Local defining functions from oriented charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Boundary
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transverse {x : E} {e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ)}
    (hx : x ∈ e.source) (ce : ContDiffAt ℝ 2 e x) (ci : ContDiffAt ℝ 2 e.symm (e x)) :
    fderiv ℝ (fun y => (e y).2) x ≠ 0 := by
  let f := fun y => (e y).2
  let pr := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have eq : f ∘ e.symm =ᶠ[𝓝 (e x)] ⇑pr := by
    filter_upwards [e.eventually_right_inverse (e.map_source hx)] with z hz
    exact congrArg Prod.snd hz
  have df : DifferentiableAt ℝ f (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact ce.snd.differentiableAt (by norm_num)
  have key := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ df (ci.differentiableAt (by norm_num)),e.left_inv hx,pr.fderiv] at key
  intro bad
  change fderiv ℝ f x = 0 at bad
  rw [bad] at key
  have con := DFunLike.congr_fun key ((0,0),1)
  exact zero_ne_one (α := ℝ) con

theorem oriented_patch {U S : Set E} (op : IsOpen U) (off : ∀ x ∈ U, x ∉ S)
    (fr : frontier U ⊆ S) (one : S ⊆ closure U) (two : S ⊆ closure (closure U)ᶜ)
    {x : E} (xs : x ∈ S) (e : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ))
    (hx : x ∈ e.source) (eq : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (ce : ContDiffAt ℝ 2 e x) (ci : ContDiffAt ℝ 2 e.symm (e x)) :
    ∃ f : E → ℝ, ContDiffAt ℝ 2 f x ∧ f x = 0 ∧ fderiv ℝ f x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (0 < f y ↔ y ∈ U) ∧ (0 ≤ f y ↔ y ∈ closure U) := by
  have split (y : E) : y ∈ closure U ↔ y ∈ U ∨ y ∈ S := by
    refine ⟨fun h => or_iff_not_imp_left.mpr fun n => fr ?_,fun h => h.elim
      (fun m => subset_closure m) (fun m => one m)⟩
    rw [op.frontier_eq]
    exact ⟨h,n⟩
  have nz := transverse hx ce ci
  rcases Lorentz.oriented_side op off fr one two e hx eq xs with pos | neg
  · refine ⟨_,ce.snd,(eq x hx).mp xs,nz,?_⟩
    filter_upwards [pos,e.open_source.mem_nhds hx] with y hy m
    exact ⟨hy.symm,by rw [split,hy,eq y m]; rw [le_iff_lt_or_eq,eq_comm (a := (0 : ℝ))]⟩
  · refine ⟨_,ce.snd.neg,neg_eq_zero.mpr ((eq x hx).mp xs),?_,?_⟩
    · simpa only [fderiv_fun_neg,neg_ne_zero] using nz
    filter_upwards [neg,e.open_source.mem_nhds hx] with y hy m
    exact ⟨by simpa using hy.symm,by rw [split,hy,eq y m,neg_nonneg]; exact le_iff_lt_or_eq⟩

end PlasmaLean.Circular.Boundary
