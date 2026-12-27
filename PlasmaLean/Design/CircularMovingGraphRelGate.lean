/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateNumber

/-! # Common smooth activation for the pressure-controlled pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

namespace Window

variable (w : Window) (b : Calibrated)

/-- A single switch for fusion, transfer and both electron relaxations. -/
def gateRaw (u : Cell) :=
  smoothTransition ((4-w.charged u)*(1.9)⁻¹) *
  smoothTransition ((w.number 2 u-0.6)*(0.15)⁻¹) *
  smoothTransition (w.mean b 0.6 u - (b.low.energy+1)) *
  smoothTransition ((b.high.energy-0.3-w.mean b 0.6 u)*(0.3)⁻¹)

theorem gateRaw_reg : Reg (fun _ => w.gateRaw b) := by
  have k := w.mean_reg b (by norm_num : (0:ℝ) < 0.6)
  have j := ((Reg.constant 4).sub (w.charged_reg b)).mul (Reg.constant (1.9)⁻¹)
  have e := ((w.number_reg b 2).sub (Reg.constant 0.6)).mul (Reg.constant (0.15)⁻¹)
  have l := k.sub (Reg.constant (b.low.energy+1))
  have h := ((Reg.constant (b.high.energy-0.3)).sub k).mul (Reg.constant (0.3)⁻¹)
  exact ((j.switch.mul e.switch).mul l.switch).mul h.switch

private theorem join_unit {x y : ℝ} (a : x ∈ Icc (0:ℝ) 1) (c : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg a.1 c.1,(mul_le_of_le_one_left c.1 a.2).trans c.2⟩

theorem gateRaw_bound (u : Cell) : w.gateRaw b u ∈ Icc 0 1 := by
  have unit (x : ℝ) : smoothTransition x ∈ Icc 0 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  exact join_unit (join_unit (join_unit (unit _) (unit _)) (unit _)) (unit _)

def gate : Activation 1 :=
  (w.gateRaw_reg b |>.range (fun _ u => w.gateRaw_bound b u)).choose

theorem gate_eq (t : ℝ) (u : Cell) : (w.gate b).value t u = w.gateRaw b u := by
  unfold gate
  rw [(w.gateRaw_reg b |>.range (fun _ u => w.gateRaw_bound b u)).choose_spec]

theorem gate_plateau (t : ℝ) {u : Cell} (c : w.charged u ≤ 2.1)
    (e : 0.75 ≤ w.number 2 u)
    (k : w.mean b 0.6 u ∈ Icc (b.low.energy + 2) (b.high.energy - 0.6)) :
    (w.gate b).value t u = 1 := by
  rw [gate_eq, gateRaw, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith [k.1]),
    smoothTransition.one_of_one_le (by linarith [k.2]),one_mul,one_mul,one_mul]

private theorem switch_pos {x : ℝ} (h : smoothTransition x ≠ 0) : 0 < x :=
  lt_of_not_ge (fun a => h (smoothTransition.zero_of_nonpos a))

theorem gate_live {t : ℝ} {u : Cell} (a : (w.gate b).value t u ≠ 0) :
    w.charged u < 4 ∧ 0.6 < w.number 2 u ∧
    w.mean b 0.6 u ∈ Ioo (b.low.energy + 1) (b.high.energy - 0.3) := by
  rw [gate_eq,gateRaw] at a
  obtain ⟨j,h⟩ := mul_ne_zero_iff.mp a
  obtain ⟨l,m⟩ := mul_ne_zero_iff.mp j
  obtain ⟨r,s⟩ := mul_ne_zero_iff.mp l
  exact ⟨by linarith [switch_pos r],by linarith [switch_pos s],
    sub_pos.mp (switch_pos m),by linarith [switch_pos h]⟩

theorem gate_physical {t : ℝ} {u : Cell} (h : Box w.M u)
    (a : (w.gate b).value t u ≠ 0) :
    w.charged u < 4 ∧ 0.6 < w.electrons u ∧
      w.meanEnergy u ∈ Ioo (b.low.energy + 1) (b.high.energy - 0.3) := by
  obtain ⟨c,e,k⟩ := w.gate_live b a
  rw [mean,eStar,max_eq_left e.le,kinetic,h.fix,w.electrons_eq h] at k
  change max (min (w.meanEnergy u) _) _ ∈ Ioo _ _ at k
  have j := (lt_max_iff.mp k.1).resolve_right (lt_irrefl _)
  have i := (max_lt_iff.mp k.2).1
  rw [w.electrons_eq h] at e
  exact ⟨c,e,(lt_min_iff.mp j).1,(min_lt_iff.mp i).resolve_right (lt_irrefl _)⟩

theorem gate_active : w.Active b 0.6 (w.gate b) := by
  intro t u h a
  obtain ⟨_,e,k,l⟩ := w.gate_physical b h a
  exact ⟨e.le,k.le,l.le⟩

theorem gate_full (t : ℝ) {u : Cell} (h : Box w.M u) (c : w.charged u ≤ 2.1)
    (e : 0.75 ≤ w.electrons u)
    (k : w.meanEnergy u ∈ Icc (b.low.energy + 2) (b.high.energy - 0.6)) :
    (w.gate b).value t u = 1 := by
  have j : w.meanEnergy u ∈ Icc (b.low.energy + 1) (b.high.energy - 0.3) :=
    ⟨by linarith [k.1],by linarith [k.2]⟩
  apply w.gate_plateau b t c
  · rwa [w.electrons_eq h]
  rw [w.mean_eq b h (by linarith) j]
  exact k

theorem gate_cap (v : Window) (h : ∀ u : Cell, v.number 4 u ≤ w.number 4 u)
    (t : ℝ) (u : Cell) : (w.gate b).value t u * v.number 4 u ≤ 4 := by
  by_cases z : (w.gate b).value t u = 0
  · rw [z,zero_mul]
    norm_num
  have r := (w.gate_live b z).1
  unfold charged at r
  refine (mul_le_of_le_one_left (v.number_nonneg b 4 u) ((w.gate b).bound t u).2).trans ?_
  linarith [w.number_nonneg b 0 u,w.number_nonneg b 1 u,w.number_nonneg b 2 u,
    w.number_nonneg b 3 u,h u]

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
