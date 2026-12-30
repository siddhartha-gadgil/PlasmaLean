/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayIntegral

/-! # Divergence and time derivatives under compact integration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


def traceMap : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := divOp
    map_add' := by intros; simp [divOp, Finset.sum_add_distrib]
    map_smul' := by intros; simp [divOp, Finset.mul_sum]
  }

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [MeasureSpace A] [OpensMeasurableSpace A] [IsFiniteMeasureOnCompacts (volume : Measure A)]

theorem compact_div {K : Set A} (cp : IsCompact K)
    {f : Space → A → Space} (d : ∀ x, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y))
    (x : Space) :
    fieldDiv (fun z => ∫ y in K, f z y) x = ∫ y in K, fieldDiv (fun z => f z y) x := by
  obtain ⟨i,h⟩ := compact_derivative cp isOpen_univ (f := f) (fun z _ => d z) (mem_univ x)
  rw [fieldDiv,h.fderiv]
  exact (traceMap.integral_comp_comm i).symm

theorem compact_time {K : Set A} (cp : IsCompact K) {u : Set ℝ} (op : IsOpen u)
    {f : ℝ → A → ℝ} (d : ∀ x ∈ u, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y))
    {g : A → ℝ} {s : ℝ} (hs : s ∈ u)
    (h : ∀ y ∈ K, HasDerivAt (fun t => f t y) (g y) s) :
    HasDerivAt (fun t => ∫ y in K, f t y) (∫ y in K, g y) s := by
  obtain ⟨i,p⟩ := compact_derivative cp op d hs
  have q := p.hasDerivAt
  rw [ContinuousLinearMap.integral_apply i] at q
  have e : (fun y => fderiv ℝ (fun t => f t y) s 1) =ᵐ[volume.restrict K] g := by
    refine ae_restrict_of_forall_mem cp.measurableSet fun y hy => ?_
    exact ((h y hy).differentiableAt.hasFDerivAt.hasDerivAt.unique (h y hy))
  rw [integral_congr_ae e] at q
  exact q

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
