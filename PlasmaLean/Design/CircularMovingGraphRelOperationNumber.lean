/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationCell

/-! # Exact counts of six physical species under local transfer and burn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {M L : ℝ} {P : Parameters} {u : Cell} {s : Sensors} (b : Calibrated)

theorem integrable_slot (a : Packed P M L u) (i : Fin 6) {φ : Space → ℝ} (c : Continuous φ) :
    Integrable (fun p => rawLaw b P u (i,p) * φ p) := by
  have h := ((cover a).test b (φ := fun y => φ y.2) (fun _ => c)).1
  exact (Measure.ae_count_iff.mp h.prod_right_ae) i

private theorem change_number (w : Window) {m K : ℝ} (r : Profile m K)
    (i j k : Fin 6) (c : Box w.M u) :
    w.changeMoment r i j u (place k (fun _ => 1)) =
      w.number i u * ((if j = k then 1 else 0) - (if i = k then 1 else 0)) := by
  simp only [Window.changeMoment,place,integral_mul_const,r.unit,one_mul,Window.number,c.fix,
    mul_sub]

theorem Covered.slot_count (a : Covered P s L u) (i : Fin 6) :
    (∫ x, rawLaw b P u (i,x)) =
      (∫ x, activated P (Or.inl rfl) (s.theta b) 0 u (i,x)) +
      transfers b u * ((if 3 = i then 1 else 0) - (if 4 = i then 1 else 0)) := by
  let φ := place i (fun _ => 1)
  have c : ∀ j, Continuous (fun x => φ (j,x)) := slot_cont i continuous_const
  have h := (a.test b (φ:=φ) c).2
  rw [(a.transfer b 0 c).2,(s.coefficients b P 0 a.box).1,s.raw_gate b a.box a.full] at h
  unfold φ integralTest at h
  rw [slot,slot,change_number _ _ _ _ _ a.fast,change_number _ _ _ _ _ a.box,
    change_number _ _ _ _ _ a.box,s.raw_fast a.box a.band] at h
  simp only [mul_one,sub_self,mul_zero,add_zero] at h
  rw [h,transfers]
  ring

theorem counts (a : Packed P M L u) :
    (∫ x, rawLaw b P u (0,x)) = -events b P u ∧
    (∫ x, rawLaw b P u (1,x)) = -events b P u ∧
    (∫ x, rawLaw b P u (2,x)) = 0 ∧
    (∫ x, rawLaw b P u (3,x)) = transfers b u ∧
    (∫ x, rawLaw b P u (4,x)) = events b P u - transfers b u ∧
    (∫ x, rawLaw b P u (5,x)) = events b P u := by
  have d := cover a
  obtain ⟨j,k,l,m,n,p⟩ :=
    activated_counts P (Or.inl rfl) ((witness a.nonneg L).theta b) 0 u
  simp only [d.slot_count b,j,k,l,m,n,p,d.count b]
  norm_num [sub_eq_add_neg]

theorem event_bound (a : Packed P M L u) : events b P u ∈ Icc 0 P.rate := by
  rw [← (cover a).count b 0]
  have h := ((witness a.nonneg L).theta b).bound 0 u
  have j := events_bound P u
  exact ⟨mul_nonneg h.1 j.1,(mul_le_of_le_one_left j.1 h.2).trans j.2⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
