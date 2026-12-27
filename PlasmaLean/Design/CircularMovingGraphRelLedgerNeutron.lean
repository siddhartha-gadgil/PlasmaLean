/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedgerEndpoint
public import PlasmaLean.Design.CircularMovingGraphRelFlux
public import PlasmaLean.Design.CircularMovingGraphRelSurvive
public import PlasmaLean.Design.CircularMovingGraphRelStocks


/-! # Neutron emission from the boosted mass shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

def incidentK (θ : ℝ) (p : Space × Space) :=
  fuelK Bosch.D θ p.1 + fuelK Bosch.Tm θ p.2

theorem incidentK_measurable (θ : ℝ) : Measurable (incidentK θ) :=
  ((fuelK_measurable _ _).comp measurable_fst).add ((fuelK_measurable _ _).comp measurable_snd)

theorem incidentK_bound (θ : ℝ) (p : Space × Space) : ‖incidentK θ p‖ ≤ 400 :=
  (norm_add_le _ _).trans ((add_le_add (fuelK_bound Collision.masses.1 θ p.1)
    (fuelK_bound Collision.masses.2.1 θ p.2)).trans (by norm_num))

/-- Compute the neutron energy independently from its emitted momentum. -/
def neutronEnergy (θ : ℝ) (p : Space × Space) (v : Space) :=
  let f := Collision.labFrame (momenta θ p)
  let w := Collision.kstar f.W • v
  Collision.H Collision.N (f.momentum (f.W-Collision.h f.W) (-w)) - Collision.N

variable {p : Space × Space}

theorem neutron_sum (pt : 0 < θ) (nz : kernel c θ p ≠ 0) {v : Space} (hv : ‖v‖ = 1) :
    neutronEnergy θ p v = Q + incidentK θ p - alphaEnergy θ p v := by
  obtain ⟨i,a,e,_,r⟩ := alpha_birth pt nz
  have f : Collision.labFrame (momenta θ p) = i.frame := by
    rw [e]
    exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  have n : neutronEnergy θ p v = i.neutronK v := by
    rw [neutronEnergy,f]
    rfl
  have d : energyAt θ p.1 ≤ 200 := by
    by_contra! h
    exact nz (by rw [kernel,window_off _ h.le,zero_mul,zero_mul])
  have t : energyAt θ p.2 ≤ 200 := by
    by_contra! h
    exact nz (by rw [kernel,window_off _ h.le,mul_zero,zero_mul])
  have b : scaled Bosch.D θ p.1 = i.u :=
    (smul_right_injective Space Collision.positive.1.ne') (congrArg Prod.fst e)
  have g : scaled Bosch.Tm θ p.2 = i.v :=
    (smul_right_injective Space Collision.positive.2.1.ne') (congrArg Prod.snd e)
  have k : incidentK θ p = i.I := by
    rw [incidentK,fuelK_eq (by norm_num [Bosch.D]) Collision.masses.1 pt d,
      fuelK_eq (by norm_num [Bosch.Tm]) Collision.masses.2.1 pt t,b,g]
    rfl
  rw [n,k,r]
  linarith only [i.kinetic_sum a hv]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {ω : Y → Space}

def neutronMean (θ : ℝ) (ν : Measure Y) (ω : Y → Space) (p : Space × Space) :=
  ∫ y, neutronEnergy θ p (ω y) ∂ν

theorem neutron_mean (pt : 0 < θ) (nz : kernel c θ p ≠ 0)
    (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0) :
    neutronMean θ ν ω p = Q+incidentK θ p-H θ p := by
  have j : Integrable ω ν := Integrable.of_bound m.aestronglyMeasurable 1 (unit.mono fun _ h => h.le)
  calc
    _ = ∫ y, Q + incidentK θ p - alphaEnergy θ p (ω y) ∂ν :=
      integral_congr_ae (unit.mono fun _ hy => neutron_sum pt nz hy)
    _ = _ := by
      rw [integral_sub (integrable_const _) (direction_int pt nz m unit).1,
        directional_mean pt nz j unit zero,integral_const,probReal_univ,one_smul]

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
