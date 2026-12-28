/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinCouple

/-! # Exact fixed-time momentum marginals of the selected kernel -/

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

open scoped ProbabilityTheory
variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {a : ∀ v : S, Segments D y i (g v) v δ}
variable {P : Measure (Route S)} {u : Piece S} {H : Route S}
variable {p : ℝ × Route S} {n : ℕ}

theorem Valid.kernel_sample (q : Valid D y i δ g H)
    (a : ∀ v : S, Segments D y i (g v) v δ) (b : NoJoin H t) (U : Set (Space × Mark)) :
    (present first last t).indicator
      (fun H => kernel a (t,H) (Prod.mk (trace H t) ⁻¹' U)) H = Splice.sample y i g t U H := by
  by_cases k : H ∈ present first last t
  · obtain ⟨n,l⟩ := q.select k
    rw [indicator_of_mem k,q.kernel_eq a b l,q.sample b l]
  rw [indicator_of_notMem k,Splice.sample]
  symm
  apply Finset.sum_eq_zero
  intro n hn
  exact indicator_of_notMem (show entry H n ∉ present beginAt endAt t from
    fun m => k (q.when_active ⟨Finset.mem_range.mp hn,m⟩)) _

theorem Complete.fixed (q : Complete h a P) (ht : t ∈ I)
    {U : Set (Space × Mark)} (m : MeasurableSet U) :
    (∫⁻ H in present first last t, kernel a (t,H) (Prod.mk (trace H t) ⁻¹' U) ∂P) =
      ∫⁻ x in D, cloud y i h (t,x) (Prod.mk x ⁻¹' U) := by
  have b : MeasurableSet (present (first (S:=S)) last t) :=
    (measurableSet_le first_meas measurable_const).inter
      (measurableSet_le measurable_const last_meas)
  rw [← lintegral_indicator b,← q.samples t ht U m]
  apply lintegral_congr_ae
  filter_upwards [q.causal,avoid q.resolution q.joined t] with H k l
  exact k.1.kernel_sample a l U

def phasePoint (p : Pair S) : Event × Mark := (observedAt trace p.1,p.2)

theorem phasePoint_meas : Measurable (phasePoint (S:=S)) :=
  (trace_observable.joint.fst.comp measurable_fst).prodMk measurable_snd

def sectionAt (t : ℝ) (U : Set (Event × Mark)) : Set (Space × Mark) :=
  (fun z => ((t,z.1),z.2)) ⁻¹' U

theorem section_meas (t : ℝ) {U : Set (Event × Mark)} (m : MeasurableSet U) :
    MeasurableSet (sectionAt t U) :=
  m.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
