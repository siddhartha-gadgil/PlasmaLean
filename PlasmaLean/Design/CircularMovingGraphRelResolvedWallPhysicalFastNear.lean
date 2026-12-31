/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastEarly

/-! # Time continuity of comparison profiles in the phase norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {χ : Weight}

theorem eval_dominated (h : Test χ) :
    ∃ b : Phase → ℝ, MemLp b 2 ν ∧ ∀ t z, |eval χ t z| ≤ b z := by
  let S (i : Fin 6) (z : ℝ × Point) := (z.2.1,i,z.2.2)
  let U := ⋃ i, S i '' tsupport (χ i)
  have c : IsCompact U :=
    isCompact_iUnion fun i => (h.supp i).isCompact.image (by unfold S; fun_prop)
  obtain ⟨C,j⟩ := h.bound
  refine ⟨_,memLp_indicator_const _ c.measurableSet.nullMeasurableSet C
    (Or.inr c.measure_lt_top.ne),?_⟩
  intro t z
  by_cases a : z ∈ U
  · rw [indicator_of_mem a]
    simpa using j t z
  rw [indicator_of_notMem a]
  have b : (t,z.1,z.2.2) ∉ tsupport (χ z.2.1) :=
    fun e => a (mem_iUnion.mpr ⟨z.2.1,_,e,rfl⟩)
  rw [eval,image_eq_zero_of_notMem_tsupport b,abs_zero]

theorem eval_mem (h : Test χ) (t : ℝ) : MemLp (eval χ t) 2 ν := by
  obtain ⟨_,m,n⟩ := eval_dominated h
  exact m.mono (h.eval_cont t).aestronglyMeasurable
    (ae_of_all _ fun z => (n t z).trans (le_abs_self _))

theorem eval_near (h : Test χ) (s : ℝ) {η : ℝ} (e : 0 < η) :
    ∀ᶠ t in 𝓝 s, Bound (eval χ t - eval χ s) η := by
  obtain ⟨_,m,n⟩ := eval_dominated h
  refine Bound.exists_of_continuous
    (Eventually.of_forall fun t => (eval_mem h t).sub (eval_mem h s))
    (strong_diff m (Eventually.of_forall fun t => (h.eval_cont t).aestronglyMeasurable)
      (h.eval_cont s).aestronglyMeasurable (Eventually.of_forall n) (n s) ?_) e
  exact fun z => ((h.cont z.2.1).comp
    (show Continuous (fun t : ℝ => (t,z.1,z.2.2)) by fun_prop)).tendsto s

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
