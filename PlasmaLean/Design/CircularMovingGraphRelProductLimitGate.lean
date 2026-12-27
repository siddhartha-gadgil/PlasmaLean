/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitReading

/-! # Convergence of physical electron moments, common activation and radiation -/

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

/-- The outer sensor count of any charged species. -/
theorem number (i : Fin 6) : Reading v u (s.v.number i) := h.count h.outer rfl i

/-- Sum of charged counts used by the common activation. -/
theorem charged : Reading v u s.v.charged :=
  ((((h.number 0).add (h.number 1)).add (h.number 2)).add (h.number 3)).add (h.number 4)

/-- Ion count weighted by squared charge for the free-free term. -/
theorem ions : Reading v u s.v.ions :=
  ((h.number 0).add (h.number 1)).add ((Reading.const 4).mul ((h.number 3).add (h.number 4)))

/-- The kinetic energy of the actual electron input to the controller. -/
theorem kinetic : Reading v u s.v.kinetic :=
  h.weighted h.outer rfl 2 (shellK_smooth
    (by linarith only [mass_bounds.1] : 0 < restEnergy Bosch.electron)).continuous

/-- The lower density denominator is positive even for vacuum cells. -/
theorem eStar : Reading v u (s.v.eStar 0.6) :=
  (h.number 2).map (f := fun x => max x 0.6) (continuous_id.max continuous_const)

/-- Convergence through the clipped electron kinetic mean, including
points where the raw electron density vanishes. -/
theorem mean : Reading v u (s.v.mean b 0.6) := by
  have p : 0 < s.v.eStar 0.6 u := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact (h.kinetic.div h.eStar p.ne').map
    ((continuous_id.min continuous_const).max continuous_const)

/-- Continuity at all four switch thresholds of the actual common activation. -/
theorem gate (t : ℝ) : Reading v u ((s.theta b).value t) := by
  unfold Reading Sensors.theta
  simp_rw [Window.gate_eq]
  have j := (((Reading.const 4).sub h.charged).mul (Reading.const (1.9)⁻¹)).smooth
  have e := (((h.number 2).sub (Reading.const 0.6)).mul (Reading.const (0.15)⁻¹)).smooth
  have l := ((h.mean b).sub (Reading.const (b.low.energy+1))).smooth
  have r := (((Reading.const (b.high.energy-0.3)).sub
    (h.mean b)).mul (Reading.const (0.3)⁻¹)).smooth
  exact ((j.mul e).mul l).mul r

/-- The physical gate is continuous along these cells despite the raw
division implicit in its definition. -/
theorem physical_gate : Reading v u (s.v.physicalGate b) := by
  have g := h.gate b 0
  unfold Reading Sensors.theta at g
  simp_rw [fun n => s.v.physicalGate_eq b 0 (h.seq n).box,
    s.v.physicalGate_eq b 0 h.limit.box] at g
  exact g

/-- Convergence of the bounded volumetric radiative loss before activation. -/
theorem radiation : Reading v u (s.v.lossRad b) := by
  have d := (h.mean b).map (f := fun x => √(2*x/3)) (by fun_prop)
  exact (((Reading.const ((5.35/160.2176634)*10)).mul
    ((h.number 2).sat 4)).mul (h.ions.sat 16)).mul d

end CellLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
