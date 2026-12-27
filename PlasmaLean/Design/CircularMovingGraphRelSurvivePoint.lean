/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurvive

/-! # Physical fuel observations on the common Gaussian launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {m θ : ℝ} {z : Space}

/-- No mass from the cut probability law lies above the incident gate. -/
theorem fuel_support (ht : θ ∈ Icc (15:ℝ) 15.01) :
    ∀ᵐ z ∂law ht, energyAt θ z ≤ 200 := by
  let d := window_filter.cut ht
  have h : Measurable (fun z => ENNReal.ofReal (d.c z / d.mass)) :=
    (d.mc.div_const _).ennreal_ofReal
  apply (ae_withDensity_iff h).mpr
  filter_upwards with z hz
  by_contra! x
  have t : d.c z = 0 := window_off _ x.le
  exact hz (by rw [t,zero_div,ENNReal.ofReal_zero])

/-- Both pressure and velocity tests remain close to the quadratic energy
through the support. The upper pressure and kinetic bounds are exact. -/
theorem fuel_point (pm : 0 < m) (hm : 1875000 < restEnergy m) (pt : 0 < θ)
    (x : energyAt θ z ≤ 200) :
    0.9998*capped θ z ≤ fuelU m θ z ∧ 0.9995*capped θ z ≤ fuelV m θ z ∧
    fuelK m θ z ≤ capped θ z := by
  have e := scaled_energy pm pt z
  have g := e.trans_le x
  have b := Collision.incident_ball hm g
  have j : 0.9998*Collision.gamma (scaled m θ z) ≤ 1 := by
    nlinarith only [Collision.gamma_sq (scaled m θ z),b,
      sq_nonneg (Collision.gamma (scaled m θ z)-1)]
  have n : 0 ≤ energyAt θ z := by unfold energyAt; positivity
  have a : 0.9998*energyAt θ z ≤ fuelU m θ z := by
    rw [fuelU_eq pm hm pt x,le_div_iff₀ (zero_lt_one.trans_le (Collision.gamma_ge _))]
    linarith only [mul_le_mul_of_nonneg_left j n]
  have d := (fuel_order hm θ z).2.2.2.2
  rw [capped,min_eq_left x]
  refine ⟨a,by linarith only [a,d,n],?_⟩
  rw [fuelK_eq pm hm pt x]
  exact (Collision.kinetic_gate hm g).2.1.trans_eq e

/-- The velocity test equals the specified rest-mass-weighted physical speed
moment. The velocity in units of light speed is p divided by total energy. -/
theorem fuelV_eq (pm : 0 < m) (hm : 1875000 < restEnergy m) (pt : 0 < θ)
    (x : energyAt θ z ≤ 200) :
    fuelV m θ z = energyAt θ z / Collision.gamma (scaled m θ z)^2 := by
  let u := scaled m θ z
  let M := restEnergy m
  have h : 0 < M := by unfold M restEnergy; positivity
  have s : (M+Collision.K M u)^2 = M^2 + M^2*‖u‖^2 := by
    rw [Collision.K,show M + M*(Collision.gamma u-1) = M*Collision.gamma u by ring,
      mul_pow,Collision.gamma_sq]
    ring
  rw [fuelV,fuelK_eq pm hm pt x,← scaled_energy pm pt z,(mass_shell s).2]
  change _ = M*‖u‖^2 / 2 / Collision.gamma u ^ 2
  rw [Collision.K,show M + M*(Collision.gamma u-1) = M*Collision.gamma u by ring]
  have p : 0 < Collision.gamma u := zero_lt_one.trans_le (Collision.gamma_ge _)
  field_simp

/-- Pressure attribution at every event. A globally bounded extension can thus
be used even when taking the time derivative before conditioning on launch. -/
theorem incident_on {c : ℝ} {p : Space × Space} (pt : 0 < θ) (nz : kernel c θ p ≠ 0) :
    fuelU Bosch.D θ p.1 + fuelU Bosch.Tm θ p.2 = incidentU θ p := by
  have d : energyAt θ p.1 ≤ 200 := by
    by_contra! j
    exact nz (by rw [kernel,window_off _ j.le,zero_mul,zero_mul])
  have e : energyAt θ p.2 ≤ 200 := by
    by_contra! j
    exact nz (by rw [kernel,window_off _ j.le,mul_zero,zero_mul])
  rw [incidentU,
    fuelU_eq (by norm_num [Bosch.D] : 0 < Bosch.D) Collision.masses.1 pt d,
    fuelU_eq (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) Collision.masses.2.1 pt e]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
