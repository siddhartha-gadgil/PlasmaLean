/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRaySmooth

/-! # Differentiation of the segment integral on compact sets -/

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


variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [MeasureSpace A] [OpensMeasurableSpace A] [IsFiniteMeasureOnCompacts (volume : Measure A)]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative is integrable on the same compact set. Keeping this
fact permits taking its trace after integration. -/
theorem compact_derivative {K : Set A} (cp : IsCompact K) {u : Set E} (op : IsOpen u)
    {f : E → A → F} (d : ∀ x ∈ u, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (x,y))
    {x : E} (hx : x ∈ u) :
    IntegrableOn (fun y => fderiv ℝ (fun z => f z y) x) K ∧
    HasFDerivAt (fun z => ∫ y in K, f z y) (∫ y in K, fderiv ℝ (fun z => f z y) x) x := by
  let i := ContinuousLinearMap.inl ℝ E A
  let D := fun z y => (fderiv ℝ (Function.uncurry f) (z,y)).comp i
  have hd (z : E) (hz : z ∈ u) (y : A) (hy : y ∈ K) :
      HasFDerivAt (fun t => f t y) (D z y) z := by
    have r : HasFDerivAt (fun t => (t,y)) i z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (𝕜 := ℝ) y z)
    exact ((d z hz y hy).differentiableAt (by simp)).hasFDerivAt.comp z r
  have cf (z : E) (hz : z ∈ u) : IntegrableOn (f z) K :=
    ContinuousOn.integrableOn_compact cp fun y hy =>
      ((d z hz y hy).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  have cd : ContinuousOn (Function.uncurry D) (u ×ˢ K) := fun p hp =>
    (((d p.1 hp.1 p.2 hp.2).continuousAt_fderiv (by simp)).clm_comp
      continuousAt_const).continuousWithinAt
  have iD : IntegrableOn (D x) K := (cd.uncurry_left _ hx).integrableOn_compact cp
  have ae : (fun y => fderiv ℝ (fun z => f z y) x) =ᵐ[volume.restrict K] D x :=
    ae_restrict_of_forall_mem cp.measurableSet fun y hy => (hd x hx y hy).fderiv
  refine ⟨iD.congr ae.symm, ?_⟩
  rw [integral_congr_ae ae]
  obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  obtain ⟨C,bC⟩ := ((isCompact_closedBall x r).prod cp).exists_bound_of_continuousOn
    (cd.mono (Set.prod_mono sub Subset.rfl))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D) (bound := fun _ => C)
    (closedBall_mem_nhds x pr) ?_ (cf x hx) iD.aestronglyMeasurable ?_
    (integrableOn_const cp.measure_lt_top.ne) ?_
  · filter_upwards [op.mem_nhds hx] with z hz using (cf z hz).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem cp.measurableSet fun y hy z hz => bC (z,y) ⟨hz,hy⟩
  · exact ae_restrict_of_forall_mem cp.measurableSet fun y hy z hz => hd z (sub hz) y hy

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
