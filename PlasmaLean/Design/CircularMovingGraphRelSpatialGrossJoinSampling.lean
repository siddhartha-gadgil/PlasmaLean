/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinStock

/-! # Preserving every joint position, species and momentum observation -/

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
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}

def samplePiece (y : SI.System W) (i : Fin 4) (g : Space → Space → ℝ)
    (t : ℝ) (U : Set (Space × Mark)) : Piece S → ℝ≥0∞ :=
  (present beginAt endAt t).indicator (fun u =>
    conditional (cloud y i (g u.1)) (t,path u t) (Prod.mk (path u t) ⁻¹' U))

def sample (y : SI.System W) (i : Fin 4) (g : Space → Space → ℝ)
    (t : ℝ) (U : Set (Space × Mark)) (H : Route S) :=
  ∑ n ∈ Finset.range (Join.length H), samplePiece y i g t U (entry H n)

theorem samplePiece_meas (a : ∀ v : S, Segments D y i (g v) v δ)
    (t : ℝ) {U : Set (Space × Mark)} (b : MeasurableSet U) :
    Measurable (samplePiece (S:=S) y i g t U) := by
  apply Measurable.indicator
  · apply measurable_from_prod_countable_right
    intro v
    exact ((a v).lift.law.sample_meas t b).comp
      ((ContinuousMap.measurable_eval t).comp measurable_snd.snd)
  exact (measurableSet_le begin_meas measurable_const).inter
    (measurableSet_le measurable_const end_meas)

theorem samples (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (ht : t ∈ I) {U : Set (Space × Mark)} (m : MeasurableSet U) :
    (∫⁻ H, sample y i g t U H ∂P) = ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U) := by
  have b := samplePiece_meas a t m
  rw [show (∫⁻ H, sample y i g t U H ∂P) = ∫⁻ u, samplePiece y i g t U u ∂poolLaw a
    from Joined.observe j b,poolLaw,lintegral_finsetSum_measure]
  refine Eq.trans ?_ (r.observations t ht _ m)
  apply Finset.sum_congr rfl
  intro v _
  rw [lintegral_map b (encode_meas v),Windows.Segments.observe,
    ← lintegral_indicator (present_meas (a v).lift.paths t)]
  apply lintegral_congr_ae
  filter_upwards with z
  by_cases p : z ∈ present (a v).B (a v).E t
  · rw [indicator_of_mem p,samplePiece,indicator_of_mem
      (show encode a v z ∈ present beginAt endAt t from p)]
    rfl
  rw [indicator_of_notMem p,samplePiece,indicator_of_notMem
    (show encode a v z ∉ present beginAt endAt t from p)]

theorem Valid.sample (q : Valid D y i δ g H) (b : NoJoin H t)
    {n : ℕ} (k : Active H t n) (U : Set (Space × Mark)) :
    Splice.sample y i g t U H =
      conditional (cloud y i (g (entry H n).1)) (t,trace H t) (Prod.mk (trace H t) ⁻¹' U) := by
  rw [Splice.sample,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr k.1)]
  · rw [q.agrees k.1 k.2,samplePiece,indicator_of_mem
      (show entry H n ∈ present beginAt endAt t from k.2)]
  intro j hj ne
  exact indicator_of_notMem (show entry H j ∉ present beginAt endAt t from
    fun p => ne (q.unique b ⟨Finset.mem_range.mp hj,p⟩ k)) _

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
