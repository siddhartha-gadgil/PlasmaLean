/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeFamily

/-! # Merging child trajectories while retaining the full parent record -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {M : S → Measure Code}

abbrev Assembly (D : Set Space) (y : SI.System W) (i : Fin 4)
    (h : Space → ℝ) (M : S → Measure Code) (P : Measure Stack) :=
  Joined (pooled M) Splice.left Splice.right (Splice.starts D y i h) (Splice.ends D y i h) P

theorem Family.assemble (r : Family D y i δ h g M) : ∃ P, Assembly D y i h M P := by
  let : Nonempty (↥token) := ⟨tag⟩
  let : StandardBorelSpace Code := StandardBorelSpace.prod
  let := r.finite
  exact Join.glue left_meas right_meas r.left r.right (T:=Prod.fst) measurable_fst
    (pooled_ae (fun v => (r.children v).strict))

theorem Family.orderly (r : Family D y i δ h g M) (j : Assembly D y i h M P) :
    ∀ᵐ H ∂P, Orderly D H := by
  filter_upwards [j.positive,j.linked,j.occurs (pooled_ae (fun v => (r.children v).paths)),
    j.occurs (pooled_ae (fun v => (r.children v).strict))] with _ k l m n
  exact ⟨k,l,m,n⟩

theorem Family.avoid (r : Family D y i δ h g M) (j : Assembly D y i h M P) (t : ℝ) :
    ∀ᵐ H ∂P, NoJoin H t := by
  have k := j.avoid right_meas r.right ((measurableSet_singleton t).prod MeasurableSet.univ)
    (Clock.packet_slice _ _ _ _ _ _)
  filter_upwards [k] with H a
  exact fun n l e => a n l ⟨e,mem_univ _⟩

theorem Family.stock (r : Family D y i δ h g M) (j : Assembly D y i h M P)
    (ht : t ∈ I) {A : Set Space} (m : MeasurableSet A) :
    P.map flatten (sight token t A) = Clock.stock D ((y.u i).moment h) t A := by
  have p := sight_meas token t m
  have b : Measurable ((sight token t A).indicator (1 : Code → ℝ≥0∞)) :=
    measurable_const.indicator p
  rw [Measure.map_apply flatten_meas p,← r.active ht m,← lintegral_indicator_one p,
    ← j.observe b,← lintegral_indicator_one (p.preimage flatten_meas)]
  apply lintegral_congr_ae
  filter_upwards [r.orderly j,r.avoid j t] with H q k
  exact (q.count k A).symm

theorem Family.merge (r : Family D y i δ h g M) (j : Assembly D y i h M P) :
    Basic D y i h (P.map flatten) := by
  let := j.finite
  have b : ContDiff ℝ ∞ h := (funext r.resolution.sum) ▸ ContDiff.sum r.resolution.smooth
  have w (x : Space) : 0 ≤ h x := by
    rw [← r.resolution.sum x]
    exact Finset.sum_nonneg fun v hv => r.resolution.nonneg v hv x
  refine ⟨inferInstance,b,w,?_,?_,?_,?_,fun _ ht _ m => r.stock j ht m,?_⟩
  · rw [Measure.map_map left_meas flatten_meas]
    exact (Measure.map_congr ((r.orderly j).mono fun _ e => e.trace_first)).trans j.starts
  · rw [Measure.map_map right_meas flatten_meas]
    exact (Measure.map_congr ((r.orderly j).mono fun _ e => e.trace_last)).trans j.ends
  · have e : ∀ᵐ u ∂P.map flatten, Splice.causal D u :=
      (ae_map_iff flatten_meas.aemeasurable Splice.causal_closed.measurableSet).mpr
        ((r.orderly j).mono fun _ u => Splice.causal_iff.mpr u.trajectory)
    exact e.mono fun _ k => Splice.causal_iff.mp k
  · apply (ae_map_iff flatten_meas.aemeasurable (measurableSet_lt begin_meas end_meas)).mpr
    exact (r.orderly j).mono fun _ e => e.live
  intro v ε z
  apply (ae_map_iff flatten_meas.aemeasurable (aligned_meas _ _)).mpr
  filter_upwards [r.orderly j,j.occurs (pooled_ae
    (fun w => (r.children w).aligned v ε (r.child_around z w)))] with H q k
  exact q.aligned k

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
