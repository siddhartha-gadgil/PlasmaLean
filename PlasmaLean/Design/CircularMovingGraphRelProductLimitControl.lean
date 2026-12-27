/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitGate

/-! # Limits of transfer and pressure feedback coefficients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {P : Parameters} {R : ℝ} {s : Sensors} {v : ℕ → Mild.Cell} {u : Mild.Cell}

namespace CellLimit

variable (h : CellLimit P s R v u) (b : Calibrated)

include h

/-- All reaction inputs to the pressure controller converge. -/
theorem reactions :
    Reading v u (events P) ∧ Reading v u (lossU P) ∧ Reading v u (birthK P) ∧
    Reading v u (birthU P) :=
  h.narrow.controller

/-- Number of fast particles selected for slowing. -/
theorem fastCount : Reading v u (s.w.number 4) := h.count h.fast s.shared 4

/-- Kinetic inventory in the fixed fast window. -/
theorem fastK : Reading v u s.w.fastK :=
  h.weighted h.fast s.shared 4 (shellK_smooth Collision.positive.2.2.1).continuous

/-- Pressure observable in the same fast window. -/
theorem fastU : Reading v u s.w.fastU :=
  h.weighted h.fast s.shared 4 (pressure_cont Collision.positive.2.2.1)

/-- The regularized transfer clock is a continuous scalar sensor. -/
theorem clock : Reading v u (fun z => Window.fastClock (s.w.number 4 z)) :=
  h.fastCount.map Window.fastClock_smooth.continuous

/-- Convergence of all three transfer rates at once. -/
theorem rates : Reading v u s.w.J ∧ Reading v u s.w.Ptr ∧ Reading v u s.w.PU :=
  ⟨h.clock.mul h.fastCount,h.clock.mul h.fastK,h.clock.mul h.fastU⟩

/-- Deposited thermal power in the electron equation. -/
theorem heat : Reading v u s.w.De :=
  h.rates.2.1.sub ((Reading.const 22.5).mul h.rates.1)

/-- The signed pressure rate, including the two actual pair moments. -/
theorem pressure : Reading v u (s.w.GU b P) :=
  (((h.reactions.2.1.sub h.reactions.2.2.2).add h.rates.2.2).sub
    ((Reading.const b.ash.pressure).mul h.rates.1))

/-- The signed cooling request converges before the scalar switch. -/
theorem power : Reading v u (s.w.Pc b P) :=
  h.heat.sub ((Reading.const ((b.high.energy-b.low.energy)/18)).mul (h.pressure b))

/-- The sum of radiation and cooling entering the cold reset. -/
theorem coldPower (t : ℝ) : Reading v u ((s.coldPower b P).val t) := by
  have d := (h.power b).sub (h.radiation b)
  exact (h.radiation b).add (d.mul d.smooth)

/-- The actual withdrawal is continuous as an activated power even at
vanishing electron density. -/
theorem removed :
    Reading v u (fun z => s.v.physicalGate b z * s.removed b P z) := by
  have k {w : Mild.Cell} (m : Box s.v.M w) :
      (s.theta b).value 0 w * (s.coldPower b P).val 0 w =
        s.v.physicalGate b w * s.removed b P w := by
    rw [← s.v.physicalGate_eq b 0 m]
    by_cases l : (s.theta b).value 0 w = 0
    · change (s.theta b).value 0 w * _ = (s.theta b).value 0 w * _
      rw [l,zero_mul,zero_mul]
    rw [s.removed_eq b P m l]
    rfl
  have d := (h.gate b 0).mul (h.coldPower b 0)
  unfold Reading at d
  simp_rw [fun n => k (h.seq n).box,k h.limit.box] at d
  exact d

/-- Common activation times the fast helium clock. -/
theorem alphaRate (t : ℝ) : Reading v u ((s.alphaRate b).val t) :=
  (Reading.const 3).mul (h.gate b t)

/-- The cold coefficient passes through a uniformly positive denominator. -/
theorem coldRate (t : ℝ) : Reading v u ((s.coldRate b P).val t) := by
  have d : 0 < s.v.eStar 0.6 u := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have a : 0 < s.v.mean b 0.6 u - b.low.energy := by
    linarith only [(s.v.bounds b (e₀ := 0.6) u).1]
  exact ((h.gate b t).mul (h.coldPower b t)).div
    (h.eStar.mul ((h.mean b).sub (Reading.const b.low.energy))) (mul_pos d a).ne'

/-- The hot coefficient uses the same positive density floor. -/
theorem hotRate (t : ℝ) : Reading v u ((s.hotRate b).val t) := by
  have d : 0 < s.v.eStar 0.6 u := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have a : 0 < b.high.energy - s.v.mean b 0.6 u := by
    linarith only [(s.v.bounds b (e₀ := 0.6) u).2]
  exact ((h.gate b t).mul h.heat).div
    (h.eStar.mul ((Reading.const b.high.energy).sub (h.mean b))) (mul_pos d a).ne'

end CellLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
