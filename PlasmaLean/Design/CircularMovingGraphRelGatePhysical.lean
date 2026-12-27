/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateControl

/-! # Identification of every coefficient on the positive phase box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal




open PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Kernel.Local.Reaction (Activation)

open Real

open Kernel.Local.Reaction (Parameters lossU birthU)

namespace Window
variable (v : Window) (b : Calibrated)

/-- The switch using raw electron density and mean, including inactive inputs. -/
def physicalGate (u : Cell) :=
  smoothTransition ((4-v.charged u)*(1.9)⁻¹) *
  smoothTransition ((v.electrons u-0.6)*(0.15)⁻¹) *
  smoothTransition (v.meanEnergy u - (b.low.energy+1)) *
  smoothTransition ((b.high.energy-0.3-v.meanEnergy u)*(0.3)⁻¹)

theorem physicalGate_eq (t : ℝ) {u : Cell} (h : Box v.M u) :
    (v.gate b).value t u = v.physicalGate b u := by
  have e := v.electrons_eq h
  by_cases p : 0.6 ≤ v.electrons u ∧
      v.meanEnergy u ∈ Icc (b.low.energy+1) (b.high.energy-0.3)
  · rw [v.gate_eq b t,gateRaw,v.mean_eq b h p.1 p.2,e,physicalGate]
  have z : (v.gate b).value t u = 0 := by
    by_contra d
    exact p (v.gate_active b t u h d)
  rw [z,physicalGate]
  rcases lt_or_ge (v.electrons u) 0.6 with a | a
  · simp only [smoothTransition.zero_of_nonpos (show (v.electrons u-0.6)*(0.15)⁻¹ ≤ 0
      by linarith),mul_zero,zero_mul]

  rcases lt_or_ge (v.meanEnergy u) (b.low.energy+1) with i | i
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr i.le),mul_zero,zero_mul]
  have q : b.high.energy - 0.3 ≤ v.meanEnergy u :=
    le_of_not_gt (fun j => p ⟨a,i,j.le⟩)
  rw [smoothTransition.zero_of_nonpos (show (b.high.energy-0.3-v.meanEnergy u)*(0.3)⁻¹ ≤ 0
    by linarith),mul_zero]

end Window

namespace Sensors
variable (s : Sensors) (b : Calibrated) (P : Parameters)

theorem live {t : ℝ} {u : Cell} (a : (s.theta b).value t u ≠ 0) :
    s.w.number 4 u ≤ 4 := by
  have i := (s.v.gate_live b a).1
  unfold Window.charged at i
  linarith [s.fast_le b u,s.v.number_nonneg b 0 u,s.v.number_nonneg b 1 u,
    s.v.number_nonneg b 2 u,s.v.number_nonneg b 3 u]

def deposited (u : Cell) := 3*s.w.fastK u - 22.5*(3*s.w.number 4 u)

def pressureRate (u : Cell) :=
  lossU P u - birthU P u + 3*s.w.fastU u - b.ash.pressure*(3*s.w.number 4 u)

def requested (u : Cell) :=
  s.deposited u - (b.high.energy-b.low.energy)/18 * s.pressureRate b P u

def radiated (u : Cell) :=
  (5.35/160.2176634)*10*s.v.electrons u*s.v.ions u*Real.sqrt (2*s.v.meanEnergy u/3)

def removed (u : Cell) :=
  s.radiated u + cooling (s.requested b P u) (s.radiated u)

theorem removed_eq {t : ℝ} {u : Cell} (h : Box s.v.M u) (z : (s.theta b).value t u ≠ 0) :
    (s.coldPower b P).val t u = s.removed b P u := by
  have a := s.v.withdrawal_live b (s.w.Pc_reg b P s.band) (limit_ge P)
    (s.request_le b P) h z
  have d : s.w.Pc b P u = s.requested b P u :=
    (s.w.feedback_eq b P (s.live b z)).2.2
  change (s.coldPower b P).val t u =
    s.radiated u + cooling (s.w.Pc b P u) (s.radiated u) at a
  rw [a,d,removed]

theorem coefficients (t : ℝ) {u : Cell} (h : Box s.v.M u) :
    let θ := s.v.physicalGate b u
    (s.alphaRate b).val t u = 3 * θ ∧
    (s.coldRate b P).val t u = θ * s.removed b P u /
      (s.v.electrons u * (s.v.meanEnergy u - b.low.energy)) ∧
    (s.hotRate b).val t u = θ * s.deposited u /
      (s.v.electrons u * (b.high.energy - s.v.meanEnergy u)) := by
  have j : (s.theta b).value t u = s.v.physicalGate b u := s.v.physicalGate_eq b t h
  obtain ⟨d,k⟩ := s.v.physical b (by norm_num : (0:ℝ) < 0.6) (s.theta b)
    (s.coldPower b P) (s.w.heating s.band) (s.v.gate_active b) t h
  dsimp only
  rw [← j,coldRate,hotRate,d,k]
  refine ⟨rfl,?_⟩
  by_cases z : (s.theta b).value t u = 0
  · simp [z]
  have v : (s.w.heating s.band).val t u = s.deposited u :=
    (s.w.feedback_eq b P (s.live b z)).1
  rw [v,s.removed_eq b P h z]
  exact ⟨rfl,rfl⟩

end Sensors

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
