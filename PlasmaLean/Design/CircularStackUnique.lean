/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BiotSavart
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Continuation from a vanishing Cartesian jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Filter Topology Fields

theorem analytic_flat_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Set Space} (conn : IsPreconnected Ω) {f : Space → E}
    (an : AnalyticOnNhd ℝ f Ω) {x : Space} (hx : x ∈ Ω)
    (flat : ∀ n : ℕ, iteratedFDeriv ℝ n f x = 0) :
    EqOn f (fun _ => 0) Ω := by
  apply an.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) conn hx
  obtain ⟨p,r,h⟩ := an x hx
  filter_upwards [Metric.eball_mem_nhds x h.r_pos] with y hy
  have sub : y - x ∈ Metric.eball (0 : Space) r := by
    simpa [Metric.mem_eball,eDist_eq_eNorm_sub] using hy
  have sum := h.hasSum_iteratedFDeriv sub
  simp only [flat,zero_apply,smul_zero,add_sub_cancel] at sum
  exact sum.unique hasSum_zero

end PlasmaLean.Circular.CoilControl
