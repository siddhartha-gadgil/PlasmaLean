/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedPacket

/-! # Polynomial growth of derivatives approaching the vacuum boundary -/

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

/-- Polynomial growth in inverse distance to the complement.
All bounds are local near each point of the complement. -/
def Growth (Ω : Set E) (f : E → F) :=
  ∀ x ∉ Ω, ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ y in 𝓝[Ω] x, ‖f y‖ * infDist y Ωᶜ ^ n ≤ C

def Jet (Ω : Set E) : ℕ → (E → F) → Prop
  | 0, f => Growth Ω f
  | n+1, f => Growth Ω f ∧ (∀ x ∈ Ω, DifferentiableAt ℝ f x) ∧
    (∀ v, Jet Ω n (fun x => fderiv ℝ f x v))

def Moderate (Ω : Set E) (f : E → F) := ∀ n, Jet Ω n f

theorem Moderate.growth (h : Moderate Ω f) : Growth Ω f := h 0
theorem Moderate.diff (h : Moderate Ω f) : ∀ x ∈ Ω, DifferentiableAt ℝ f x := (h 1).2.1
theorem Moderate.derive (h : Moderate Ω f) (v : E) :
    Moderate Ω (fun x => fderiv ℝ f x v) := fun n => (h (n+1)).2.2 v

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Growth.bound {C : ℝ} (h : ∀ y ∈ Ω, ‖f y‖ ≤ C) : Growth Ω f := by
  intro x _
  refine ⟨0,|C|,abs_nonneg _,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [pow_zero,mul_one]
  exact (h y hy).trans (le_abs_self _)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem Growth.continuous (c : Continuous f) : Growth Ω f := by
  intro x _
  refine ⟨0,‖f x‖+1,by positivity,?_⟩
  have h : ∀ᶠ y in 𝓝[Ω] x, ‖f y‖ < ‖f x‖ + 1 :=
    (c.norm.continuousWithinAt).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h] with y hy
  simpa using hy.le

theorem Moderate.smooth (h : ContDiff ℝ ∞ f) : Moderate Ω f := by
  intro n
  induction n generalizing f with
  | zero => exact Growth.continuous h.continuous
  | succ n ih =>
    refine ⟨Growth.continuous h.continuous,fun x _ => h.differentiable (by simp) x,?_⟩
    exact fun v => ih ((contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const)

theorem Jet.congr {n : ℕ} {f' : E → F} (o : IsOpen Ω) (h : Jet Ω n f) (e : EqOn f f' Ω) :
    Jet Ω n f' := by
  have t {u v : E → F} (g : Growth Ω u) (b : EqOn u v Ω) : Growth Ω v := by
    intro x hx
    obtain ⟨k,C,p,a⟩ := g x hx
    refine ⟨k,C,p,?_⟩
    filter_upwards [a,self_mem_nhdsWithin] with y hy m
    rwa [← b m]
  induction n generalizing f f' with
  | zero => exact t h e
  | succ n ih =>
    refine ⟨t h.1 e,fun x hx => (h.2.1 x hx).congr_of_eventuallyEq
      (e.symm.eventuallyEq_of_mem (o.mem_nhds hx)),?_⟩
    intro v
    apply ih (h.2.2 v)
    intro x hx
    dsimp only
    rw [(e.eventuallyEq_of_mem (o.mem_nhds hx)).fderiv_eq]

theorem Moderate.congr {f' : E → F} (o : IsOpen Ω)
    (h : Moderate Ω f) (e : EqOn f f' Ω) : Moderate Ω f' :=
  fun n => (h n).congr o e

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
