/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSISources

/-! # Thermal velocity and abundance of the exact homogeneous populations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

def population (h : t ∈ I) : Fin 4 → Measure Space :=
  ![z.deuterons t,z.tritons t,z.electrons h,z.slow t]

def vel (t : ℝ) : Fin 4 → ℝ :=
  ![fuelEnergy (Kernel.law a.ht) (fuelV Bosch.D a.θ) z.u t,
    fuelEnergy (Kernel.law a.ht) (fuelV Bosch.Tm a.θ) z.v t,
    z.electronV t,a.p.ash.velocity*z.control.ash t]

def velWeight (i : Fin 4) (p : Space) := rest i*‖Profile.speedVector (rest i) p‖^2/2

theorem vel_sum (t : ℝ) : ∑ i, vel z t i = z.measured t := by
  simp [Fin.sum_univ_four,vel,Zone.measured,Zone.ion,survivorV]
  ring

theorem v_eq (m : ℝ) (p : Space) : Capped.speedField m p = Profile.speedVector m p := by
  simp [Profile.speedVector,shellK,Capped.speedField,Capped.shellEnergy]

theorem pop_number (h : t ∈ I) (i : PulseSpecies) :
    (population z h (position i)).real univ = z.number i t := by
  obtain ⟨f,g,_,r⟩ := z.particle_counts h
  cases i
  · exact f.trans (z.fuels h).1.symm
  · exact g.trans (z.fuels h).2.symm
  · exact r

theorem pop_flux (h : t ∈ I) (i : Fin 4) :
    (∫ p, speed i p ∂population z h i) = 0 := by
  obtain ⟨f,g⟩ := fuel_laws a.ht z.d h
  obtain ⟨s,e⟩ := z.profile_laws h
  simp_rw [speed,v_eq,integral_smul]
  suffices (∫ p, Profile.speedVector (rest i) p ∂population z h i) = 0 by
    rw [this,smul_zero]
  fin_cases i
  · exact f.current
  · exact g.current
  · exact e.current
  · exact s.current

theorem profile_vel {m r : ℝ} (p : Profile m r) :
    (∫ v, m*‖Profile.speedVector m v‖^2/2 ∂p.law) = p.velocity := by
  simp_rw [← (Profile.physical_pair m _).2]
  exact (p.mean_eq _).symm

theorem pop_vel (h : t ∈ I) (i : Fin 4) :
    (∫ p, velWeight i p ∂population z h i) = vel z t i := by
  fin_cases i
  · exact (survivor_readout a.ht (by norm_num [Bosch.D] : 0 < Bosch.D)
      Collision.masses.1 (z.d.du t h).1 (z.d.fraction h)).2.2
  · exact (survivor_readout a.ht (by norm_num [Bosch.Tm] : 0 < Bosch.Tm)
      Collision.masses.2.1 (z.d.dv t h).1 (z.d.flip.fraction h)).2.2
  · exact (profile_vel (z.control.profile h)).trans (z.control.values h).2.2
  · have e : 0 ≤ z.control.ash t := sub_nonneg.mpr (z.s.counts h).2.1
    change (∫ p, velWeight 3 p ∂z.slow t) = a.p.ash.velocity*z.control.ash t
    rw [Zone.slow,integral_smul_measure,ENNReal.toReal_ofReal e,smul_eq_mul,mul_comm]
    exact congrArg (· * z.control.ash t) (profile_vel _)

/-- The species temperature is obtained by dividing the physical velocity
moment by the surviving number. The drift is zero by spherical symmetry. -/
theorem pop_temp (h : t ∈ I) (i : PulseSpecies) :
    2/3*vel z t (position i) = z.number i t*z.temperature i t := by
  have p : 0 < z.number i t := by
    refine lt_trans ?_ (z.numbers h i).1
    cases i <;> norm_num [Operating.charge]
  obtain ⟨u,v⟩ := survivor_velocity a.ht z.d h
  cases i
  · rw [Zone.temperature,central_eq a.ht (by norm_num [Bosch.D]) Collision.masses.1 u]
    simp [Zone.number,position,vel,fuelTemp] at p ⊢
    field_simp
  · rw [Zone.temperature,central_eq a.ht (by norm_num [Bosch.Tm]) Collision.masses.2.1 v]
    simp [Zone.number,position,vel,fuelTemp] at p ⊢
    field_simp
  · simp [Zone.number,Zone.temperature,position,vel]

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
