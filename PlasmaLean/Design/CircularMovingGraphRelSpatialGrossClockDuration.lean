/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockParticipants

/-! # No instantly removed packets in the spatial laws -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem SpatialLaw.bounds (h : SpatialLaw D ρ S μ B E X) :
    ∀ᵐ y ∂μ, 0 < E y ∧ B y < 10 := by
  have a : ∀ᵐ y ∂μ, E y ≠ 0 := by
    have m := measurableSet_singleton (0:ℝ)
    have q := h.stops m MeasurableSet.univ
    rw [off_live D ρ m MeasurableSet.univ (by norm_num),packet_slice] at q
    rw [ae_iff]
    simpa using q
  have b : ∀ᵐ y ∂μ, B y ≠ 10 := by
    have m := measurableSet_singleton (10:ℝ)
    have q := h.rectangle m MeasurableSet.univ
    rw [off_live D ρ m MeasurableSet.univ (by norm_num),packet_slice] at q
    rw [ae_iff]
    simpa using q
  filter_upwards [a,b] with y e d
  exact ⟨lt_of_le_of_ne (h.motion y).last.1 e.symm,lt_of_le_of_ne (h.motion y).first.2 d⟩

theorem supports {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {U : Y → ℝ × Space}
    (m : Measurable U) (p : ν.map U = live D ρ a + packet D S 0 10)
    (r : Rates D M S) :
    ∀ᵐ y ∂ν, (U y).1 = a ∨ 0 < S (U y).1 (U y).2 := by
  let Q (z : ℝ × Space) := z.1 = a ∨ 0 < S z.1 z.2
  have k : MeasurableSet {z | Q z} :=
    (measurableSet_eq_fun measurable_fst measurable_const).union
      (measurableSet_lt measurable_const r.meas)
  apply (ae_map_iff (p:=Q) m.aemeasurable k).mp
  rw [p,ae_add_measure_iff]
  constructor
  · apply (ae_map_iff (p:=Q) (show Measurable (fun x : Space => (a,x)) by fun_prop).aemeasurable k).mpr
    exact ae_of_all _ fun _ => Or.inl rfl
  rw [ae_iff,packet,withDensity_apply _ (show MeasurableSet {z | ¬Q z} from k.compl)]
  refine (lintegral_congr_ae (g:=fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem k.compl] with z hz
  exact ENNReal.ofReal_of_nonpos (le_of_not_gt (fun d => hz (Or.inr d)))

theorem SpatialLaw.duration (h : SpatialLaw D ρ S μ B E X) :
    ∀ᵐ y ∂μ, B y < E y := by
  obtain ⟨_,_,_,_,_,w,c⟩ := h.accepted
  have m (v : Y → ℝ) (k : Measurable v) : Measurable (fun y => (v y,X y (v y))) :=
    k.prodMk (h.joint.comp (k.prodMk measurable_id))
  filter_upwards [h.bounds,supports (m B h.birth) h.starts (w.rates c),
    supports (m E h.stop) h.ends (w.rates c).neg] with y k q r
  refine lt_of_le_of_ne (h.motion y).order ?_
  intro l
  change B y = 0 ∨ 0 < S (B y) (X y (B y)) at q
  change E y = 10 ∨ 0 < -S (E y) (X y (E y)) at r
  rw [l] at q
  rw [l] at k
  exact (neg_pos.mp (r.resolve_left k.2.ne)).not_ge (q.resolve_left k.1.ne').le

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
