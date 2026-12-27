/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelFluxPressure

/-! # Pressure and velocity observations of the two actual fuel launches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Relativistic kinetic energy for a fuel with quadratic coefficient m.
The cap extends the physical observable outside the cut launch support. -/
def fuelK (m θ : ℝ) (z : Space) := min 200 (Collision.K (restEnergy m) (scaled m θ z))

/-- Pressure observation on the same incident ion. -/
def fuelU (m θ : ℝ) (z : Space) := pressureAt (restEnergy m) (fuelK m θ z)

/-- Half the rest mass times squared velocity on the same ion. -/
def fuelV (m θ : ℝ) (z : Space) := velocityAt (restEnergy m) (fuelK m θ z)

variable {m θ : ℝ} {z : Space}

/-- Measurability of the physical kinetic test. -/
theorem fuelK_measurable (m θ : ℝ) : Measurable (fuelK m θ) := by
  unfold fuelK Collision.K Collision.gamma scaled
  fun_prop

/-- Measurability of the pressure test. -/
theorem fuelU_measurable (m θ : ℝ) : Measurable (fuelU m θ) := by
  have h := fuelK_measurable m θ
  unfold fuelU pressureAt
  fun_prop

/-- Measurability of the velocity test. -/
theorem fuelV_measurable (m θ : ℝ) : Measurable (fuelV m θ) := by
  have h := fuelK_measurable m θ
  unfold fuelV velocityAt
  fun_prop

/-- All three tests use the same point of the mass shell. -/
theorem fuel_order (hm : 1875000 < restEnergy m) (θ : ℝ) (z : Space) :
    0 ≤ fuelV m θ z ∧ fuelV m θ z ≤ fuelU m θ z ∧ fuelU m θ z ≤ fuelK m θ z ∧
    fuelK m θ z ≤ 200 ∧
    fuelU m θ z-fuelV m θ z ≤ fuelU m θ z*(200/(1875000+200)) := by
  have k : fuelK m θ z ∈ Icc (0:ℝ) 200 :=
    ⟨le_min (by norm_num) (mul_nonneg (by linarith only [hm])
      (sub_nonneg.mpr (Collision.gamma_ge _))),min_le_left _ _⟩
  obtain ⟨a,b,c,d⟩ := velocity_bounds (by norm_num) hm.le k
  exact ⟨a,b,c,k.2,d⟩

/-- The kinetic test is globally bounded for the depletion derivative. -/
theorem fuelK_bound (hm : 1875000 < restEnergy m) (θ : ℝ) (z : Space) :
    ‖fuelK m θ z‖ ≤ 200 := by
  obtain ⟨a,b,c,d,_⟩ := fuel_order hm θ z
  rw [Real.norm_of_nonneg ((a.trans b).trans c)]
  exact d

/-- The pressure test is globally bounded for the depletion derivative. -/
theorem fuelU_bound (hm : 1875000 < restEnergy m) (θ : ℝ) (z : Space) :
    ‖fuelU m θ z‖ ≤ 200 := by
  obtain ⟨a,b,c,d,_⟩ := fuel_order hm θ z
  rw [Real.norm_of_nonneg (a.trans b)]
  exact c.trans d

/-- The velocity test is globally bounded for the depletion derivative. -/
theorem fuelV_bound (hm : 1875000 < restEnergy m) (θ : ℝ) (z : Space) :
    ‖fuelV m θ z‖ ≤ 200 := by
  obtain ⟨a,b,c,d,_⟩ := fuel_order hm θ z
  rw [Real.norm_of_nonneg a]
  exact (b.trans c).trans d

/-- The cap leaves the actual relativistic kinetic energy unchanged through
the whole accepted incident range. -/
theorem fuelK_eq (pm : 0 < m) (hm : 1875000 < restEnergy m) (pt : 0 < θ)
    (x : energyAt θ z ≤ 200) :
    fuelK m θ z = Collision.K (restEnergy m) (scaled m θ z) := by
  have g := (scaled_energy pm pt z).trans_le x
  exact min_eq_right ((Collision.kinetic_gate hm g).2.1.trans g)

/-- On the support, the pressure test is exactly the summand in incidentU. -/
theorem fuelU_eq (pm : 0 < m) (hm : 1875000 < restEnergy m) (pt : 0 < θ)
    (x : energyAt θ z ≤ 200) :
    fuelU m θ z = energyAt θ z / Collision.gamma (scaled m θ z) := by
  rw [fuelU,fuelK_eq pm hm pt x,scaled_pressure pm pt]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
