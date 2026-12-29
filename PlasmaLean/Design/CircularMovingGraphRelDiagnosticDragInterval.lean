/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticDragPulse

/-! # Exact occupancy of any intermediate energy interval -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace Diagnostic

open ReactionLaw PlasmaLean.Contract

namespace Drag

variable {τ c e t y z : ℝ} {g : ℝ → ℝ}

/-- No energy uncertainty. The lower threshold is strict and the upper
one weak, hence the lower age endpoint is included and the upper one excluded. -/
theorem count_interval (j : History g t) (p : 0 < τ) (q : 0 < c)
    (r : 0 < y) (s : y < z) (m : z < e) (h : τ * cross c e y ≤ t) :
    count t y (energy τ c e) g - count t z (energy τ c e) g =
      ∫ u in Ico (τ * cross c e z) (τ * cross c e y), g u := by
  have a := r.trans s
  have b := a.trans m
  have k := mul_pos p (cross_pos q a m)
  have sub : Ico (τ * cross c e z) (τ * cross c e y) ⊆ Ico 0 t :=
    Ico_subset_Ico k.le h
  have c₀ : Measurable (energy τ c e) := energy_continuous.measurable
  unfold count
  rw [← integral_sub (j.finite_channel (y:=y) c₀) (j.finite_channel (y:=z) c₀),
    ← inter_eq_self_of_subset_right sub,← setIntegral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with u
  by_cases v : z < energy τ c e u
  · have n : u ∉ Ico (τ * cross c e z) (τ * cross c e y) :=
      fun d => ((above p q b a).mp v).not_ge d.1
    rw [channel_inside (s.trans v), channel_inside v,sub_self,indicator_of_notMem n]
  rw [channel_outside (not_lt.mp v),sub_zero]
  by_cases d : y < energy τ c e u
  · have w : u ∈ Ico (τ * cross c e z) (τ * cross c e y) :=
      ⟨not_lt.mp (mt (above p q b a).mpr v),(above p q b r).mp d⟩
    rw [channel_inside d,indicator_of_mem w]
  have n : u ∉ Ico (τ * cross c e z) (τ * cross c e y) :=
    fun w => d ((above p q b r).mpr w.2)
  rw [channel_outside (not_lt.mp d),indicator_of_notMem n]

theorem interval_lower (j : History g t) (p : 0 < τ) (q : 0 < c)
    (r : 0 < y) (s : y < z) (m : z < e) (h : τ * cross c e y ≤ t) :
    (τ * cross c z y) * g 0 ≤
      count t y (energy τ c e) g - count t z (energy τ c e) g := by
  have a := r.trans s
  have b := a.trans m
  have k := mul_pos p (cross_pos q a m)
  have d := mul_pos p (cross_pos q r s)
  have v : τ * cross c e y - τ * cross c e z = τ * cross c z y := by
    rw [← cross_add q b a r,mul_add,add_sub_cancel_left]
  have l := sub_pos.mp (v.trans_gt d)
  have sub : Ico (τ * cross c e z) (τ * cross c e y) ⊆ Ico 0 t :=
    Ico_subset_Ico k.le h
  rw [count_interval j p q r s m h,← v,← interval_const l.le]
  exact setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne)
    (j.finite.mono_set sub) measurableSet_Ico fun _ w =>
      j.mono ⟨le_rfl,(k.trans l).trans_le h⟩ (sub w) (sub w).1

end Drag

end Diagnostic

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
