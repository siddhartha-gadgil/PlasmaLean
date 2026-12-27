/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelChannel
public import PlasmaLean.Design.CircularMovingGraphRelCollisionSmooth

/-! # Standard Gaussian variables for the relativistic D–T kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Same cut Gaussian probability as the nominal 15 keV launch. The sampled
quadratic energy is now a momentum coordinate. -/
abbrev law {θ : ℝ} (hθ : θ ∈ Icc 15 15.01) := (window_filter.cut hθ).law

/-- Momentum divided by rest mass in units with light speed one. -/
def scaled (m θ : ℝ) (z : Space) := (299792458:ℝ)⁻¹ • ((√(m/θ))⁻¹ • z)

/-- Actual physical momentum pair in keV/c for two standard Gaussian draws. -/
def momenta (θ : ℝ) (z : Space × Space) : Space × Space :=
  (Collision.D • scaled Bosch.D θ z.1,Collision.T • scaled Bosch.Tm θ z.2)

/-- Classical relative energy of the standardized pair. It is the original
Gaussian comparison variable of N-462. -/
def E₀ (θ : ℝ) (z : Space × Space) :=
  relative Bosch.D Bosch.Tm (physicalPair Bosch.D Bosch.Tm θ z)

/-- Physical relative energy of a laboratory momentum pair. -/
def energy (p : Space × Space) := (Collision.labFrame p).W-Collision.M

/-- Lab flux multiplier per product of lab number densities. -/
def flux (p : Space × Space) :=
  let e := Collision.H Collision.D p.1 * Collision.H Collision.T p.2
  299792458*(Real.sqrt ((e-⟪p.1,p.2⟫)^2 - Collision.D^2*Collision.T^2) / e)

/-- Physical accepted rate before the incident selection factors. -/
def nuclear (c : ℝ) (p : Space × Space) :=
  gate (energy p) * (sigma c (energy p) * flux p)

/-- Full accepted kernel on the original standard draws, in 10⁻²² cubic metres
per second. The two incident acceptance factors also appear in each reaction. -/
def kernel (c θ : ℝ) (z : Space × Space) :=
  window (energyAt θ z.1) * window (energyAt θ z.2) * nuclear c (momenta θ z)

/-- The same 199 and 200 keV cutoffs apply to quadratic momentum energy. -/
theorem scaled_energy {m θ : ℝ} (hm : 0 < m) (ht : 0 < θ) (z : Space) :
    Collision.x (restEnergy m) (scaled m θ z) = energyAt θ z := by
  rw [Collision.x,scaled,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,inv_pow,inv_pow,Real.sq_sqrt (by positivity)]
  unfold restEnergy energyAt
  field_simp

/-- The Gaussian relative energy is exactly the comparison energy of the
physical pair, with the SI factors canceled. -/
theorem relative_scaled (θ : ℝ) (z : Space × Space) :
    Collision.reduced * ‖scaled Bosch.D θ z.1-scaled Bosch.Tm θ z.2‖^2/2 = E₀ θ z := by
  have e : Collision.reduced*((299792458:ℝ)⁻¹)^2/2 =
      Bosch.D*Bosch.Tm/(Bosch.D+Bosch.Tm) := by
    norm_num [Collision.reduced,Collision.M,Collision.D,Collision.T,restEnergy,Bosch.D,Bosch.Tm]
  rw [scaled,scaled,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,E₀,relative,← e]
  change _ = _ * ‖(√(Bosch.D/θ))⁻¹ • z.1-(√(Bosch.Tm/θ))⁻¹ • z.2‖^2
  ring

/-- The true rate on any bounded physical pair agrees with the incident channel. -/
theorem physical_eq (c : ℝ) (i : Collision.Incident) : nuclear c (i.pD,i.pT) = channel c i := by
  have e : Collision.labFrame (i.pD,i.pT) = i.frame :=
    Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  rw [nuclear,energy,e]
  rfl

variable {θ c : ℝ} {z : Space × Space}

/-- Construct the exact lab event from a standardized pair satisfying the two
incident acceptance windows. -/
def pair (ht : 0 < θ) (d : energyAt θ z.1 ≤ 200) (t : energyAt θ z.2 ≤ 200) :
    Collision.Incident :=
  ⟨scaled Bosch.D θ z.1,scaled Bosch.Tm θ z.2,
    (scaled_energy (by norm_num [Bosch.D] : 0 < Bosch.D) ht z.1).trans_le d,
    (scaled_energy (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) ht z.2).trans_le t⟩

/-- The accepted channel uses a common incident pair and Gaussian comparison variable. -/
theorem pair_eq (c : ℝ) (ht : 0 < θ) (d : energyAt θ z.1 ≤ 200) (t : energyAt θ z.2 ≤ 200) :
    let i := pair ht d t
    momenta θ z = (i.pD,i.pT) ∧ i.E₀ = E₀ θ z ∧
    i.X = energyAt θ z.1+energyAt θ z.2 ∧ nuclear c (momenta θ z) = channel c i := by
  exact ⟨rfl,relative_scaled θ z,
    congrArg₂ (·+·) (scaled_energy (by norm_num [Bosch.D] : 0 < Bosch.D) ht z.1)
      (scaled_energy (by norm_num [Bosch.Tm] : 0 < Bosch.Tm) ht z.2),
    physical_eq c (pair ht d t)⟩

/-- Every nonzero event comes from an accepted physical pair. Hence the physical
energy, angle and daughter estimates apply at every such point of the kernel. -/
theorem kernel_active (ht : 0 < θ) (nz : kernel c θ z ≠ 0) :
    ∃ i : Collision.Incident, i.Accepted ∧ momenta θ z = (i.pD,i.pT) ∧ i.E₀ = E₀ θ z ∧
      i.X = energyAt θ z.1+energyAt θ z.2 ∧ nuclear c (momenta θ z) = channel c i := by
  have d : energyAt θ z.1 ≤ 200 := by
    by_contra! p
    exact nz (by rw [kernel,window_off _ p.le,zero_mul,zero_mul])
  have t : energyAt θ z.2 ≤ 200 := by
    by_contra! p
    exact nz (by rw [kernel,window_off _ p.le,mul_zero,zero_mul])
  obtain ⟨r,s,f,v⟩ := pair_eq c ht d t
  refine ⟨pair ht d t,active (c := c) ?_,r,s,f,v⟩
  intro eq
  exact nz (by rw [kernel,v,eq,mul_zero])

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
