/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellExtend

/-! # Extending a small displacement while fixing the exterior -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open Metric

theorem small_move {S V : Set Space} (cp : IsCompact S) (op : IsOpen V) (sub : S ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space → Space, (∀ x ∈ S, ‖f x‖ ≤ δ) →
      (∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ δ*dist x y) →
      ∃ e : Space ≃ₜ Space, (∀ x ∈ S, e x = x + f x) ∧ ∀ x ∉ V, e x = x := by
  classical
  obtain ⟨κ,pk,extend⟩ := small_extension
  obtain ⟨r,pr,inc⟩ := cp.exists_thickening_subset_open op sub
  refine ⟨min κ (κ*r),lt_min pk (mul_pos pk pr),?_⟩
  intro f bd lip
  let g := fun x => if x ∈ V then f x else 0
  have inS (x) (hx : x ∈ S) : g x = f x := ite_eq_left (sub hx)
  have out (x) (hx : x ∉ V) : g x = 0 := ite_eq_right hx
  have cross (x) (hx : x ∈ S) (y) (hy : y ∉ V) : dist (g x) (g y) ≤ κ * dist x y := by
    rw [inS x hx,out y hy,dist_zero_right]
    have sep : r ≤ dist x y := le_of_not_gt fun h =>
      hy (inc (mem_thickening_iff.mpr ⟨x,hx,by rwa [dist_comm]⟩))
    exact (bd x hx).trans ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left sep pk.le))
  have lg : ∀ x ∈ S ∪ Vᶜ, ∀ y ∈ S ∪ Vᶜ, dist (g x) (g y) ≤ κ * dist x y := by
    rintro x (hx|hx) y (hy|hy)
    · rw [inS x hx,inS y hy]
      exact (lip x hx y hy).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
    · exact cross x hx y hy
    · rw [dist_comm,dist_comm x]
      exact cross y hy x hx
    · rw [out x hx,out y hy,dist_self]
      exact mul_nonneg pk.le dist_nonneg
  obtain ⟨e,eq⟩ := extend _ _ lg
  refine ⟨e,fun x hx => ?_,fun x hx => ?_⟩
  · rw [eq x (Or.inl hx),inS x hx]
  · rw [eq x (Or.inr hx),out x hx,add_zero]

end PlasmaLean.Circular.Construction.Flow.Persist
