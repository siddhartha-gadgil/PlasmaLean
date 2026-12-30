/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDepartureVelocity

/-! # Negligible delayed motion at almost every launch location -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Departure
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree
variable {r v T : ℝ} {x : Space}

theorem delayed_null (p : Gross.Tree.Kinetic.Dynamics D y i P) :
    P (⋂ n : ℕ, delayed i v n) = 0 := by
  have r : ∀ᵐ z ∂P, z ∉ ⋂ n : ℕ, delayed i v n := by
    filter_upwards [p.motion,positive_life p.toProcess] with z h t m
    obtain ⟨u,(a : 0 < u),b⟩ :=
      mem_nhdsGT_iff_exists_Ioc_subset.mp (fast_motion h t (mem_iInter.mp m 0).1)
    obtain ⟨n,q⟩ := (scale_lim.eventually (gt_mem_nhds a)).exists
    obtain ⟨s,k,l⟩ := mem_iUnion₂.mp (mem_iInter.mp m n).2
    exact b ⟨k.1,k.2.trans (le_of_lt q)⟩ l
  rw [ae_iff] at r
  simp only [not_not] at r
  exact r

def source (P : Measure Book) (i : Fin 4) (v : ℝ) (n : ℕ) :=
  (P.restrict (delayed i v n)).map (fun z => particlePosition z 0)

theorem source_univ (P : Measure Book) (i : Fin 4) (v : ℝ) (n : ℕ) :
    source P i v n univ = P (delayed i v n) := by
  rw [source,Measure.map_apply (position_meas 0) MeasurableSet.univ]
  simp

theorem zero_density (p : Gross.Tree.Kinetic.Dynamics D y i P) :
    ∀ᵐ x ∂volume, (⨅ n, (source P i v n).rnDeriv volume x) = 0 := by
  have := p.finite
  have m : Measurable (fun x => ⨅ n, (source P i v n).rnDeriv volume x) :=
    Measurable.iInf fun _ => Measure.measurable_rnDeriv _ _
  apply (lintegral_eq_zero_iff m).mp
  have l := tendsto_measure_iInter_atTop (μ:=P) (s:=delayed i v)
    (fun n => (delayed_meas n).nullMeasurableSet) delayed_mono ⟨0,measure_ne_top _ _⟩
  rw [delayed_null p] at l
  refine le_antisymm (ge_of_tendsto l ?_) zero_le
  filter_upwards with n
  refine (lintegral_mono (fun x => iInf_le _ n)).trans ?_
  exact Measure.lintegral_rnDeriv_le.trans_eq (source_univ P i v n)

theorem small (p : Gross.Tree.Kinetic.Dynamics D y i P) (v : ℝ) :
    ∀ᵐ x ∂volume, ∀ η : ℝ≥0∞, 0 < η → ∃ n : ℕ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      source P i v n (closedBall x r) < η * volume (ball x r) := by
  have := p.finite
  have m (n : ℕ) : IsFiniteMeasure (source P i v n) := by unfold source; infer_instance
  have b := ae_all_iff.mpr fun n => Besicovitch.ae_tendsto_rnDeriv (source P i v n) volume
  filter_upwards [zero_density (v:=v) p,b] with x a k η h
  obtain ⟨n,j⟩ := iInf_lt_iff.mp (a.trans_lt h)
  refine ⟨n,?_⟩
  filter_upwards [self_mem_nhdsWithin,(k n).eventually (gt_mem_nhds j)] with r (u : 0 < r) z
  have q : volume (closedBall x r) = volume (ball x r) := by
    rw [Measure.addHaar_closedBall _ _ u.le,Measure.addHaar_ball _ _ u.le]
  have l : volume (closedBall x r) ≠ 0 :=
    q.trans_ne (isOpen_ball.measure_pos volume (nonempty_ball.mpr u)).ne'
  rw [← q]
  exact (ENNReal.div_lt_iff (Or.inl l) (Or.inl isBounded_closedBall.measure_lt_top.ne)).mp z

end Departure

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
