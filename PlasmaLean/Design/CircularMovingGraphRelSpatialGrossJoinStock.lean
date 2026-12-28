/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinIndex

/-! # Every fixed-time spatial inventory is unchanged by gluing -/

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

def sight (S : Finset Space) (t : ℝ) (U : Set Space) : Set (Piece S) :=
  {u | beginAt u ≤ t ∧ t ≤ endAt u ∧ path u t ∈ U}

def occupied (S : Finset Space) (t : ℝ) (U : Set Space) : Set (Route S) :=
  {H | first H ≤ t ∧ t ≤ last H ∧ trace H t ∈ U}

theorem sight_meas (S : Finset Space) (t : ℝ) {U : Set Space} (m : MeasurableSet U) :
    MeasurableSet (sight S t U) :=
  (measurableSet_le begin_meas measurable_const).inter
    ((measurableSet_le measurable_const end_meas).inter
      (m.preimage (eval_cont.measurable.comp (measurable_const.prodMk measurable_id))))

theorem occupied_meas (S : Finset Space) (t : ℝ) {U : Set Space} (m : MeasurableSet U) :
    MeasurableSet (occupied S t U) :=
  (measurableSet_le first_meas measurable_const).inter
    ((measurableSet_le measurable_const last_meas).inter
      (m.preimage (trace_meas.comp (measurable_const.prodMk measurable_id))))

theorem pool_stock (r : Windows.Resolved D y i δ S h g a)
    (ht : t ∈ I) {U : Set Space} (m : MeasurableSet U) :
    poolLaw a (sight S t U) = stock D ((y.u i).moment h) t U := by
  rw [poolLaw,sum_apply]
  have b (v : S) : ((a v).μ.map (encode a v)) (sight S t U) =
      Clock.live D ((y.u i).moment (g v)) t ({t} ×ˢ U) := by
    rw [Measure.map_apply (encode_meas v) (sight_meas S t m),live_slice _ _ _ m]
    exact (a v).lift.paths.active t ht U m
  simp only [b]
  rw [Finset.sum_coe_sort S (fun v => Clock.live D ((y.u i).moment (g v)) t ({t} ×ˢ U)),
    ← sum_apply,r.partition.live,live_slice _ _ _ m]

theorem Valid.count (q : Valid D y i δ g H) (b : NoJoin H t) (U : Set Space) :
    ∑ n ∈ Finset.range (Join.length H), (sight S t U).indicator (1 : Piece S → ℝ≥0∞)
      (entry H n) = (occupied S t U).indicator 1 H := by
  by_cases l : t ∈ Icc (first H) (last H)
  · obtain ⟨n,k⟩ := q.select l
    have eq : entry H n ∈ sight S t U ↔ H ∈ occupied S t U := by
      simp only [sight,occupied,mem_ofPred_eq,q.agrees k.1 k.2,k.2.1,k.2.2,l.1,l.2,true_and]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr k.1)]
    · by_cases u : H ∈ occupied S t U
      · rw [indicator_of_mem (eq.mpr u),indicator_of_mem u]
        rfl
      rw [indicator_of_notMem (mt eq.mp u),indicator_of_notMem u]
    intro j hj ne
    apply indicator_of_notMem
    exact fun u => ne (q.unique b ⟨Finset.mem_range.mp hj,u.1,u.2.1⟩ k)
  rw [indicator_of_notMem (show H ∉ occupied S t U from fun u => l ⟨u.1,u.2.1⟩)]
  exact Finset.sum_eq_zero fun n hn => indicator_of_notMem
    (show entry H n ∉ sight S t U from fun u =>
      l (q.when_active ⟨Finset.mem_range.mp hn,u.1,u.2.1⟩)) _

theorem active (r : Windows.Resolved D y i δ S h g a) (j : Finished h a P)
    (ht : t ∈ I) {U : Set Space} (m : MeasurableSet U) :
    P (occupied S t U) = stock D ((y.u i).moment h) t U := by
  have p := sight_meas S t m
  have b : Measurable ((sight S t U).indicator (1 : Piece S → ℝ≥0∞)) :=
    measurable_const.indicator p
  rw [← pool_stock r ht m,← lintegral_indicator_one p,
    ← Joined.observe j b,← lintegral_indicator_one (occupied_meas S t m)]
  apply lintegral_congr_ae
  filter_upwards [valid r j,avoid r j t] with H q k
  exact (q.count k U).symm

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
