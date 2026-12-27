/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRadialPopulation

/-! # The full charge, current and pressure tensor on the reacting solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- Net charge in units of elementary charge per initial electron. -/
def netCharge (h : t ∈ Icc (0:ℝ) 10) :=
  (z.deuterons t).real univ + (z.tritons t).real univ +
    2*((z.slow t).real univ + (z.helium t).real univ) - (z.electrons h).real univ

/-- Signed physical velocity moment of all five charged populations. -/
def netCurrent (h : t ∈ Icc (0:ℝ) 10) :=
  (∫ p, Profile.speedVector Collision.D p ∂z.deuterons t) +
  (∫ p, Profile.speedVector Collision.T p ∂z.tritons t) +
  (2:ℝ) • ((∫ p, Profile.speedVector Collision.A p ∂z.slow t) +
    (∫ p, Profile.speedVector Collision.A p ∂z.helium t)) -
  (∫ p, Profile.speedVector (restEnergy Bosch.electron) p ∂z.electrons h)

/-- Full charged stress per initial electron in keV. Neutral products escape
the charged inventory and contribute no term to this observable. -/
def totalStress (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :=
  stress (z.deuterons t) Collision.D x y +
  stress (z.tritons t) Collision.T x y +
  stress (z.slow t) Collision.A x y +
  stress (z.electrons h) (restEnergy Bosch.electron) x y +
  stress (z.helium t) Collision.A x y

/-- Retained ash exactly balances the charges of both depleted fuels. -/
theorem charge_zero (h : t ∈ Icc (0:ℝ) 10) : z.netCharge h = 0 := by
  obtain ⟨f,g,r,s⟩ := z.particle_counts h
  rw [netCharge,f,g,r,s]
  ring

/-- All constitutive velocity integrals of the current exist and vanish.
Each separate vanishing is an immediate consequence of its momentum law. -/
theorem current_zero (h : t ∈ Icc (0:ℝ) 10) : z.netCurrent h = 0 := by
  obtain ⟨f,g⟩ := fuel_laws a.ht z.d h
  obtain ⟨s,e⟩ := z.profile_laws h
  rw [netCurrent,deuterons,tritons,f.current,g.current,s.current,e.current,
    (z.fast_law h).current,zero_add,zero_add,smul_zero,sub_self]

/-- Exact tensorial pressure throughout the pulse, evaluated at any two
vectors. The density and energy unit factors are still to be applied. -/
theorem stress_exact (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :
    z.totalStress h x y = 32*⟪x,y⟫ := by
  obtain ⟨s,e⟩ := z.profile_laws h
  rw [totalStress,deuterons,tritons,fuel_stress a.ht z.d h x y,s.tensor,
    e.tensor,(z.fast_law h).tensor]
  linarith only [congrArg (fun r : ℝ => r*⟪x,y⟫) (z.pressure h)]

/-- The same reacting region has zero charge and current and scalar pressure
32 keV per initial electron at every pulse time, including both endpoints. -/
theorem physical_moments (h : t ∈ Icc (0:ℝ) 10) :
    z.netCharge h = 0 ∧ z.netCurrent h = 0 ∧
    ∀ x y : Space, z.totalStress h x y = 32*⟪x,y⟫ :=
  ⟨z.charge_zero h,z.current_zero h,z.stress_exact h⟩

/-- The measured tensor, converted to pascals using the actual initial
electron number density and the keV-to-joule factor. -/
def pascalTensor (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :=
  (N*10^20)*Fusion.keV*z.totalStress h x y

/-- The physical tensor agrees with the pressure used for equilibrium. -/
theorem pascal_tensor (h : t ∈ Icc (0:ℝ) 10) (x y : Space) :
    z.pascalTensor h x y = z.pascal t*⟪x,y⟫ := by
  rw [pascalTensor,z.stress_exact h,z.pressure_constant h,Fusion.keV]
  ring

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
