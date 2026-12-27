/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildCompare

/-! # Inverse transformation, uniqueness and local kinetic estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : ℝ → ℝ → X →ₗᵢ[ℝ] X} {F : ℝ → X → X}
  {T ρ t s : ℝ} {K : ℝ≥0} {x₀ : X} {f y : ℝ → X}

theorem Solves.initial (e : Solves U ρ F x₀ T f) (g : Streaming U) (p : 0 ≤ T) :
    f 0 = x₀ := by
  simpa only [g.carry_unit,intervalIntegral.integral_same,add_zero] using e.equation 0 ⟨le_rfl,p⟩

theorem Solves.restrict (e : Solves U ρ F x₀ T f) (h : t ≤ T) :
    Solves U ρ F x₀ t f := ⟨e.cont,fun _ u => e.equation _ (Icc_subset_Icc_right h u)⟩

omit [NormedSpace ℝ X] in
theorem Gain.restrict (b : Gain F K T) (h : t ≤ T) :
    Gain F K t := ⟨b.joint,fun _ u => b.lip _ (Icc_subset_Icc_right h u)⟩

variable [CompleteSpace X]

theorem Solves.path (e : Solves U ρ F x₀ T f) (b : Gain F K T) (g : Streaming U) :
    Path (moving U ρ F) x₀ T (fun t => carry U ρ t 0 (f t)) := by
  refine ⟨(g.carry_cont ρ).comp (continuous_id.prodMk (continuous_const.prodMk e.cont)),?_⟩
  intro t h
  have j : Continuous (fun s => carry U ρ s t (F s (f s))) :=
    (g.carry_cont ρ).comp (continuous_id.prodMk (continuous_const.prodMk (b.along e.cont)))
  rw [e.equation t h,ODE.picard_apply,map_add,g.carry_chain,g.carry_unit,
    ← (carry U ρ t 0).intervalIntegral_comp_comm (j.intervalIntegrable ..)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [moving]
  rw [g.carry_chain,g.carry_chain,g.carry_unit]

theorem Solves.unique (b : Gain F K T) (g : Streaming U)
    (p : Solves U ρ F x₀ T f) (q : Solves U ρ F x₀ T y) : EqOn f y (Icc 0 T) := by
  intro t h
  have d := Path.unique (b.moving g ρ) (p.path b g) (q.path b g) h
  simpa only [g.carry_chain,g.carry_unit] using congrArg (carry U ρ 0 t) d

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
