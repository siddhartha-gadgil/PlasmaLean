/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinCode
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinInterior

/-! # Gluing the velocity-window laws of an SI record -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}

theorem pool_ae {R : Piece S → Prop} (m : MeasurableSet {u | R u})
    (p : ∀ v : S, ∀ᵐ z ∂(a v).μ, R (encode a v z)) : ∀ᵐ u ∂poolLaw a, R u := by
  rw [poolLaw,← Measure.sum_fintype,Measure.ae_sum_iff]
  exact fun v => (ae_map_iff (encode_meas v).aemeasurable m).mpr (p v)

theorem pool_strict : ∀ᵐ u ∂poolLaw a, beginAt u < endAt u :=
  pool_ae (measurableSet_lt begin_meas end_meas)
    (fun v => (a v).lift.observations.mono fun _ k => k.1.strict)

def starts (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  Clock.live D ((y.u i).moment h) 0 + Clock.packet D (Windows.transfer y i h) 0 10

def ends (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ) :=
  Clock.live D ((y.u i).moment h) 10 + Clock.packet D (-Windows.transfer y i h) 0 10

theorem pool_starts (r : Windows.Resolved D y i δ S h g a) :
    (poolLaw a).map left = starts D y i h + exchange D y i S g := by
  rw [poolLaw,← Measure.sum_fintype,Measure.map_sum left_meas.aemeasurable,Measure.sum_fintype]
  refine Eq.trans ?_ r.starts
  apply Finset.sum_congr rfl
  intro v _
  rw [Measure.map_map left_meas (encode_meas v)]
  rfl

theorem pool_ends (r : Windows.Resolved D y i δ S h g a) :
    (poolLaw a).map right = ends D y i h + exchange D y i S g := by
  rw [poolLaw,← Measure.sum_fintype,Measure.map_sum right_meas.aemeasurable,Measure.sum_fintype]
  refine Eq.trans ?_ r.ends
  apply Finset.sum_congr rfl
  intro v _
  rw [Measure.map_map right_meas (encode_meas v)]
  rfl

def Finished (h : Space → ℝ) (a : ∀ v : S, Segments D y i (g v) v δ) (P : Measure (Route S)) :=
  Joined (poolLaw a) left right (starts D y i h) (ends D y i h) P

theorem glue [Nonempty S] (r : Windows.Resolved D y i δ S h g a) :
    ∃ P, Finished h a P := by
  let : StandardBorelSpace (Piece S) := StandardBorelSpace.prod
  exact Join.glue left_meas right_meas (pool_starts r) (pool_ends r)
    (T:=Prod.fst) measurable_fst pool_strict

theorem avoid {P : Measure (Route S)} (r : Windows.Resolved D y i δ S h g a)
    (j : Finished h a P) (t : ℝ) :
    ∀ᵐ H ∂P, ∀ n, n+1 < Join.length H → endAt (entry H n) ≠ t := by
  have k := Joined.avoid j right_meas (pool_ends r)
    ((measurableSet_singleton t).prod MeasurableSet.univ)
    (Clock.packet_slice _ _ _ _ _ _)
  filter_upwards [k] with H h
  exact fun n l e => h n l ⟨e,mem_univ _⟩

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
