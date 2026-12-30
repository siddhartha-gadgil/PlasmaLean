/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedGrowthCompose

/-! # Uniform vanishing to every order at a smooth compact cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

/-- No isolated exterior points where a nonzero derivative could survive. -/
structure Region (Ω : Set E) : Prop where
  op : IsOpen Ω
  outside : Ωᶜ ⊆ closure (interior Ωᶜ)

structure Flat (Ω : Set E) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x ∉ Ω, f x = 0

theorem Flat.derivative (o : Region Ω) (h : Flat Ω f) : Flat Ω (fderiv ℝ f) := by
  have c := (contDiff_infty_iff_fderiv.mp h.smooth).2
  refine ⟨c,?_⟩
  have s : interior Ωᶜ ⊆ {x | fderiv ℝ f x = 0} := by
    intro x hx
    have e : f =ᶠ[𝓝 x] (fun _ => 0) :=
      (show ∀ᶠ y in 𝓝 x, y ∈ interior Ωᶜ from isOpen_interior.mem_nhds hx).mono fun y hy => h.zero y (interior_subset hy)
    change fderiv ℝ f x = 0
    rw [e.fderiv_eq]; simp
  exact fun _ hx => closure_minimal s (isClosed_eq c.continuous continuous_const) (o.outside hx)

theorem Flat.derive (o : Region Ω) (h : Flat Ω f) (v : E) :
    Flat Ω (fun x => fderiv ℝ f x v) :=
  ⟨(h.derivative o).smooth.clm_apply contDiff_const,fun x hx => by
    rw [(h.derivative o).zero x hx]; rfl⟩

variable [FiniteDimensional ℝ E]

theorem Flat.power (o : Region Ω) (h : Flat Ω f) (x : E) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closedBall x 1, ∀ z ∈ closedBall x 1, z ∉ Ω →
      ‖f y‖ ≤ C * ‖y-z‖^n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,b⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
    exact ⟨|C|,abs_nonneg _,fun y hy _ _ _ => by
      rw [pow_zero,mul_one]; exact (b y hy).trans (le_abs_self _)⟩
  | succ n ih =>
    obtain ⟨C,p,b⟩ := ih (h.derivative o)
    refine ⟨C,p,?_⟩
    intro y hy z hz a
    have m := (convex_closedBall x (1:ℝ)).inter (convex_closedBall z ‖y-z‖)
    have u : ∀ w ∈ closedBall x 1 ∩ closedBall z ‖y-z‖,
        ‖fderiv ℝ f w‖ ≤ C * ‖y-z‖ ^ n := fun w hw =>
      (b w hw.1 z hz a).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_iff_norm.mp hw.2) n) p)
    have e := m.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => h.smooth.differentiable (by simp) w) u
      (show z ∈ _ from ⟨hz,mem_closedBall_self (norm_nonneg _)⟩)
      (show y ∈ _ from ⟨hy,mem_closedBall_iff_norm.mpr le_rfl⟩)
    rw [h.zero z a,sub_zero,mul_assoc,← pow_succ] at e
    exact e

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
