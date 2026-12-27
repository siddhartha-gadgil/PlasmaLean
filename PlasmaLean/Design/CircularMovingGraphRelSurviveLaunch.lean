/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurvivePoint

/-! # Fuel launch pressure and kinetic calibration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {m θ : ℝ}

/-- Combined initial pressure observation of the two equally abundant ions,
per initial electron. -/
def launchFuel (ht : θ ∈ Icc (15:ℝ) 15.01) :=
  ((∫ z, fuelU Bosch.D θ z ∂law ht)+(∫ z, fuelU Bosch.Tm θ z ∂law ht))/2

/-- Combined true kinetic energy at launch in the same normalization. -/
def launchKinetic (ht : θ ∈ Icc (15:ℝ) 15.01) :=
  ((∫ z, fuelK Bosch.D θ z ∂law ht)+(∫ z, fuelK Bosch.Tm θ z ∂law ht))/2

/-- Survivor pressure in both fuels. -/
def survivorU (ht : θ ∈ Icc (15:ℝ) 15.01) (u v : ℝ → Space → ℝ) (t : ℝ) :=
  fuelEnergy (law ht) (fuelU Bosch.D θ) u t + fuelEnergy (law ht) (fuelU Bosch.Tm θ) v t

/-- Survivor velocity moment in both fuels. -/
def survivorV (ht : θ ∈ Icc (15:ℝ) 15.01) (u v : ℝ → Space → ℝ) (t : ℝ) :=
  fuelEnergy (law ht) (fuelV Bosch.D θ) u t + fuelEnergy (law ht) (fuelV Bosch.Tm θ) v t

/-- Particle stock of a single fuel per initial electron. -/
def fuelCount (ht : θ ∈ Icc (15:ℝ) 15.01) (u : ℝ → Space → ℝ) (t : ℝ) :=
  (∫ z, u t z ∂law ht)/2

/-- Physical temperature observable of one surviving fuel. -/
def fuelTemp (ht : θ ∈ Icc (15:ℝ) 15.01) (m : ℝ) (u : ℝ → Space → ℝ) (t : ℝ) :=
  2/3*(fuelEnergy (law ht) (fuelV m θ) u t / fuelCount ht u t)

/-- The three fuel tests are integrable for the cut law. -/
theorem fuel_int (ht : θ ∈ Icc (15:ℝ) 15.01) (hm : 1875000 < restEnergy m) :
    Integrable (fuelK m θ) (law ht) ∧ Integrable (fuelU m θ) (law ht) ∧
      Integrable (fuelV m θ) (law ht) :=
  ⟨.of_bound (fuelK_measurable _ _).aestronglyMeasurable _ (ae_of_all _ (fuelK_bound hm θ)),
    .of_bound (fuelU_measurable _ _).aestronglyMeasurable _ (ae_of_all _ (fuelU_bound hm θ)),
    .of_bound (fuelV_measurable _ _).aestronglyMeasurable _ (ae_of_all _ (fuelV_bound hm θ))⟩

/-- Individual pressure and kinetic launch tests for either calibrated fuel. -/
theorem one_launch (ht : θ ∈ Icc (15:ℝ) 15.01) (a : Launch (law ht) (capped θ))
    (pm : 0 < m) (hm : 1875000 < restEnergy m) :
    22.49 < (∫ z, fuelU m θ z ∂law ht) ∧
    (∫ z, fuelU m θ z ∂law ht) ≤ (∫ z, fuelK m θ z ∂law ht) ∧
    (∫ z, fuelK m θ z ∂law ht) ≤ 22.5 := by
  have pt : 0 < θ := by linarith only [ht.1]
  obtain ⟨k,i,_⟩ := fuel_int ht hm
  have l := integral_mono_ae (a.integrable.const_mul 0.9998) i
    ((fuel_support ht).mono fun _ hx => (fuel_point pm hm pt hx).1)
  rw [integral_const_mul,a.mean] at l
  refine ⟨lt_of_lt_of_le (by norm_num) l,
    integral_mono i k (fun z => (fuel_order hm θ z).2.2.1),?_⟩
  exact (integral_mono_ae k a.integrable
    ((fuel_support ht).mono fun _ hx => (fuel_point pm hm pt hx).2.2)).trans_eq a.mean

/-- The calibrated launch supplies the pressure target and true kinetic
energy bound simultaneously, on the same physical fuel laws. -/
theorem launch_bounds (ht : θ ∈ Icc (15:ℝ) 15.01) (a : Launch (law ht) (capped θ)) :
    launchFuel ht ∈ Ioc (22.49:ℝ) 22.5 ∧
    launchFuel ht ≤ launchKinetic ht ∧ launchKinetic ht ≤ 22.5 := by
  obtain ⟨l,i,j⟩ := one_launch ht a (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1
  obtain ⟨k,r,s⟩ := one_launch ht a (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.masses.2.1
  unfold launchFuel launchKinetic
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [l,i,j,k,r,s]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
