/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatChannels

/-! # Restoring SI units in the complete energy balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open RelBackground

/-- One unit of spatially integrated energy in joules. The pressure unit
converts the normalized energy density. Restoring metres contributes the
cubic factor because space is measured in light-seconds. -/
def jouleUnit := pressureUnit * SI.light^3

/-- The energy conversion is positive. -/
theorem jouleUnit_pos : 0 < jouleUnit :=
  mul_pos (by norm_num [pressureUnit,Fusion.keV]) (pow_pos light_pos 3)

/-- The same conversion applies to the field energies in both conventions. -/
theorem field_units {ε : ℝ} (he : 0 < ε) :
    ε * electricUnit ε ^ 2 * SI.light^3 = jouleUnit ∧
    magneticUnit ε ^ 2 * SI.light^3 = permeability ε * jouleUnit := by
  rw [(units he).1,(units he).2.1,mul_assoc]
  exact ⟨rfl,rfl⟩

variable {D : Set Space} {B t : ℝ} {b : Calibrated} {P : Parameters} {u : ℝ → Space → Cell}

/-- Exact power conversion at all times, with the SI coordinate change. -/
theorem cooling_integral (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) (t : ℝ) :
    (∫ z, cooling b P u t z) = jouleUnit * Every.removed b P u t := by
  let f (z : Space) := Rel.Transfer.rawLoss b P (u t z)
  change (∫ z, pressureUnit * f (SI.light⁻¹ • z)) = (pressureUnit * SI.light^3) * ∫ z, f z
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f light_pos.le,
    show Module.finrank ℝ Space = 3 by simp [Space],smul_eq_mul,mul_assoc]

/-- The integrated SI dose is exactly the loss in the same six-cell solution. -/
theorem dose (h : Source D B (cooling b P u)) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, gain D (cooling b P u) t z) = jouleUnit * ∫ r in (0:ℝ)..t, Every.removed b P u r := by
  rw [(h.spatial_balance ht).2,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun r _ => cooling_integral b P u r)

/-- At every time the particle and field energy remaining, plus cumulative
energy extracted or radiated, is constant in joules. Both conventions for
the prescribed magnetic background give this identity. -/
theorem conserve {x₀ : Total} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} (e : Every.EnergyBalance b P u x₀ U H J)
    (h : Source D B (cooling b P u)) :
    ∃ k : MemLp H 2 volume, ∀ A : MaxwellGroup.State, A = 0 ∨ A = coilState k →
      ∀ t ∈ Icc (0:ℝ) 10, jouleUnit * Every.stored U A J u t +
        (∫ z, gain D (cooling b P u) t z) = jouleUnit * Every.stored U A J u 0 := by
  obtain ⟨k,w⟩ := e.window
  refine ⟨k,?_⟩
  intro A ha t ht
  rw [dose h ht,← mul_add,(w A ha).1 0 (left_mem_Icc.mpr (by norm_num)) t ht]

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
