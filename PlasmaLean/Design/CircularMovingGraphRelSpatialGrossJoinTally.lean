/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinRate

/-! # Additivity of all velocity observations over joined segments -/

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
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}
variable {f : Event × Space → ℝ≥0∞}

theorem Valid.tally (q : Valid D y i δ g H) (b : Interior H t)
    (f : Event × Space → ℝ≥0∞) :
    rate first last trace f (t,H) =
      ∑ n ∈ Finset.range (Join.length H), rate beginAt endAt
        (fun u => path u) f (t,entry H n) := by
  by_cases l : t ∈ Icc (first H) (last H)
  · obtain ⟨n,k⟩ := q.select l
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr k.1)]
    · rw [rate_live l,rate_live k.2,q.agrees k.1 k.2,(q.local b k).deriv_eq]
    intro m hm ne
    exact rate_off (fun p => ne (q.unique b.noJoin ⟨Finset.mem_range.mp hm,p⟩ k))
  rw [rate_off l]
  exact (Finset.sum_eq_zero fun n hn =>
    rate_off (fun p => l (q.when_active ⟨Finset.mem_range.mp hn,p⟩))).symm

theorem Valid.additive (q : Valid D y i δ g H) (m : Measurable f) :
    score first last trace f H =
      ∑ n ∈ Finset.range (Join.length H), score beginAt endAt
        (fun u => path u) f (entry H n) := by
  have b (n : ℕ) (_ : n ∈ Finset.range (Join.length H)) :
      Measurable (fun t => rate beginAt endAt (fun u => path u) f (t,entry H n)) :=
    (piece_meas.rate_meas m).comp (measurable_id.prodMk measurable_const)
  unfold score
  rw [← lintegral_finsetSum _ b]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (interior H)] with t k
  exact q.tally k f

theorem velocity_observable (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (m : Measurable f) :
    (∫⁻ z, f z ∂velocities P first last trace) =
      ∫⁻ u, score beginAt endAt (fun u => path u) f u ∂poolLaw a := by
  let := Joined.finite j
  rw [trace_observable.test m,← Joined.observe j (piece_meas.score_meas m)]
  exact lintegral_congr_ae ((valid r j).mono fun _ q => q.additive m)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
