/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationNumber

/-! # Kinetic energy of the consumed fuel and both daughter populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {M L : ℝ} {P : Parameters} {u : Cell} {s : Sensors} (b : Calibrated)

def kinetic (b : Calibrated) (P : Parameters) (u : Cell) (i : Fin 6) :=
  ∫ x, rawLaw b P u (i,x) * shellK (masses i) x

theorem total_kinetic (a : Packed P M L u) :
    ∑ i, kinetic b P u i = Q * events b P u - removed b P u := by
  let v := witness a.nonneg L
  have d : Covered P v L u := cover a
  have c (i : Fin 6) : Continuous (fun x => Window.kineticTest (i,x)) :=
    (shellK_smooth (masses_pos i)).continuous
  obtain ⟨i,h⟩ := d.test b (φ:=Window.kineticTest) c
  rw [integral_prod _ i,integral_count] at h
  refine h.trans ?_
  unfold integralTest
  rw [v.control_kinetic b P 0 d.box,
    show Window.kineticTest = (fun y => Kernel.kineticTest (masses y.1) y.2) from rfl,
    activated_kinetic,d.count b,Sensors.loss]
  have z : (v.theta b).value 0 u * (v.coldPower b P).val 0 u = removed b P u := by
    rw [removed,← v.raw_loss b P d.box d.fuel d.band d.full,
      ← v.v.physicalGate_eq b 0 d.box]
    change _ = (v.theta b).value 0 u * v.removed b P u
    by_cases j : (v.theta b).value 0 u = 0
    · simp [j]
    rw [v.removed_eq b P d.box j]
  rw [z,sub_eq_add_neg]

theorem fuel_score (a : Packed P M L u) :
    rawScore P fuelK u =
    (∫ x, Kernel.Local.Reaction.density P takeD u x * shellK Collision.D x) +
    (∫ x, Kernel.Local.Reaction.density P takeT u x * shellK Collision.T x) := by
  obtain ⟨d,i⟩ := outlet_D.score_eq P u (shellK_smooth Collision.positive.1).continuous
  obtain ⟨t,j⟩ := outlet_T.score_eq P u (shellK_smooth Collision.positive.2.1).continuous
  rw [← i,← j,← score_raw P _ a.fuel,score,score,score,Kernel.Local.count,
    Kernel.Local.count,Kernel.Local.count,← integral_add d t]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp [Kernel.Local.pairDensity,Kernel.Local.observe,takeD,takeT,fuelK]
  ring

private theorem off (w : Window) {m K : ℝ} (r : Profile m K)
    {i j k : Fin 6} (f : Space → ℝ) (c : i ≠ k) (d : j ≠ k) :
    w.changeMoment r i j u (place k f) = 0 := by
  simp [Window.changeMoment,place,c,d]

private theorem unaltered (d : Covered P s L u) (i : Fin 6)
    (c : (4:Fin 6) ≠ i) (j : (3:Fin 6) ≠ i) (m : (2:Fin 6) ≠ i) :
    kinetic b P u i = rawGate b u *
      ∫ x, net P u (i,x) * shellK (masses i) x := by
  let φ := place i (shellK (masses i))
  have k : ∀ j, Continuous (fun x => φ (j,x)) := slot_cont i (shellK_smooth (masses_pos i)).continuous
  have h := (d.test b (φ:=φ) k).2
  rw [(d.transfer b 0 k).2] at h
  unfold φ integralTest at h
  rw [slot,slot,off _ _ _ c j,off _ _ _ m m,off _ _ _ m m,activated_integral,d.gate b] at h
  simpa only [kinetic,mul_zero,add_zero] using h

theorem fuel_kinetic (a : Packed P M L u) :
    kinetic b P u 0 + kinetic b P u 1 = -lossK b P u := by
  rw [unaltered b (cover a) 0 (by norm_num) (by norm_num) (by norm_num),
    unaltered b (cover a) 1 (by norm_num) (by norm_num) (by norm_num),lossK,fuel_score a]
  simp only [fun x => (net_slots P u x).1,fun x => (net_slots P u x).2.1,neg_mul,integral_neg]
  change _ * -(∫ x, Kernel.Local.Reaction.density P takeD u x * shellK Collision.D x)
    + _ * -(∫ x, Kernel.Local.Reaction.density P takeT u x * shellK Collision.T x) = _
  ring

theorem alpha_kinetic (a : Packed P M L u) :
    kinetic b P u 4 = produced b P u - deposit b u := by
  let v := witness a.nonneg L
  have d : Covered P v L u := cover a
  let φ := place 4 (shellK Collision.A)
  have k : ∀ j, Continuous (fun x => φ (j,x)) :=
    slot_cont 4 (shellK_smooth Collision.positive.2.2.1).continuous
  have h := (d.test b (φ:=φ) k).2
  rw [(d.transfer b 0 k).2,(v.coefficients b P 0 d.box).1,v.raw_gate b d.box d.full] at h
  unfold φ integralTest at h
  rw [slot,slot,off v.v b.low _ (by norm_num) (by norm_num),
    off v.v b.high _ (by norm_num) (by norm_num),
    show shellK Collision.A = Kernel.kineticTest Collision.A from rfl,activated_birthK,d.gate b,
    birthK,score_raw P _ d.fuel] at h
  have p : v.w.changeMoment b.ash 4 3 u (place 4 (Kernel.kineticTest Collision.A)) =
      -(∫ x, Window.alphaGate x * u (4,x) * shellK Collision.A x) := by
    rw [Window.changeMoment,d.band]
    simp [place]
    rfl
  rw [p] at h
  refine h.trans ?_
  rw [produced,deposit_formula]
  ring

theorem neutron_kinetic (a : Packed P M L u) :
    kinetic b P u 5 = Q * events b P u + lossK b P u - produced b P u := by
  let v := witness a.nonneg L
  have d : Covered P v L u := cover a
  have c (i : Fin 6) : Continuous (Kernel.kineticTest (masses i)) :=
    (shellK_smooth (masses_pos i)).continuous
  have j := activated_kinetic P (Or.inl rfl) (v.theta b) 0 u
  rw [integral_prod _ (activated_integrable P u (Or.inl rfl) (v.theta b) 0 c),
    integral_count,d.count b] at j
  have k (i : Fin 6) := activated_integral P (Or.inl rfl) (v.theta b) 0 u i
    (Kernel.kineticTest (masses i))
  simp_rw [k,d.gate b] at j
  simp [Fin.sum_univ_succ,fun x => (net_slots P u x).1,fun x => (net_slots P u x).2.1,
    fun x => (net_slots P u x).2.2.1,fun x => (net_slots P u x).2.2.2.1,
    fun x => (net_slots P u x).2.2.2.2.1,integral_neg] at j
  rw [unaltered b d 5 (by norm_num) (by norm_num) (by norm_num),lossK,fuel_score a,
    produced,← score_raw P _ a.fuel]
  have e := birthK_eq P u
  unfold birthK at e
  rw [e,← j]
  simp only [show masses 0 = Collision.D by rfl,show masses 1 = Collision.T by rfl,
    show masses 4 = Collision.A by rfl,show Kernel.kineticTest = shellK by rfl]
  ring

/-- The four populations resolved by the thermal ledger, in physical species order. -/
theorem thermal_kinetic (a : Packed P M L u) :
    ∑ i : Fin 4, kinetic b P u i.castSucc.castSucc =
      deposit b u - lossK b P u - radiation b u - extracted b P u := by
  have h := total_kinetic b a
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at h
  change _ + kinetic b P u 4 + kinetic b P u 5 = _ at h
  rw [alpha_kinetic b a,neutron_kinetic b a] at h
  rw [extracted]
  linarith only [h]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
