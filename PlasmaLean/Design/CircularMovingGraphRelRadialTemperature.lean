/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialFlow

/-! # Central temperatures in the actual velocity law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Rest-mass temperature computed from velocity relative to the physical
bulk flow. The numerator uses actual relativistic velocities, in units of c. -/
def centralTemp {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01)
    (m : ℝ) (u : ℝ → Space → ℝ) (t : ℝ) :=
  2/3*((∫ z, (restEnergy m*‖velocity m θ z-flowVelocity ht m u t‖^2/2)*u t z ∂law ht) /
    (∫ z, u t z ∂law ht))

variable {θ c q t m : ℝ} {u v : ℝ → Space → ℝ}

/-- At zero drift the temperature built from the central second moment agrees
with the pressure ledger diagnostic. The kinetic cap is inert almost surely. -/
theorem central_eq (ht : θ ∈ Icc (15:ℝ) 15.01) (pm : 0 < m)
    (hm : 1875000 < restEnergy m) (z : flowVelocity ht m u t = 0) :
    centralTemp ht m u t = fuelTemp ht m u t := by
  have p : 0 < θ := by linarith only [ht.1]
  have e : (∫ y, (restEnergy m*‖velocity m θ y‖^2/2)*u t y ∂law ht) =
      ∫ y, fuelV m θ y*u t y ∂law ht := by
    refine integral_congr_ae ?_
    filter_upwards [fuel_support ht] with y h
    simp only [physical_velocity_sq pm hm p h]
  simp only [centralTemp,z,sub_zero,e,fuelTemp,fuelEnergy,fuelCount,
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]

/-- Both temperatures are central second moments of the actual survivor
velocities, with positive particle inventories on the entire pulse. -/
theorem physical_temperatures (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (a : Launch (law ht) (capped θ)) (h : t ∈ Icc (0:ℝ) 10) :
    0 < fuelCount ht u t ∧ 0 < fuelCount ht v t ∧
    centralTemp ht Bosch.D u t ∈ Ioo (2*17/3:ℝ) 17.25 ∧
    centralTemp ht Bosch.Tm v t ∈ Ioo (2*17/3:ℝ) 17.25 := by
  obtain ⟨p,q⟩ := survivor_velocity ht d h
  obtain ⟨_,l,r,k,g⟩ := survivor_bounds hc ht d a h
  rw [central_eq ht (by norm_num [Bosch.D]) Collision.masses.1 p,
    central_eq ht (by norm_num [Bosch.Tm]) Collision.masses.2.1 q]
  exact ⟨lt_trans (by norm_num) l.1,lt_trans (by norm_num) r.1,k,g⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
