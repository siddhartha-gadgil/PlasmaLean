/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryMoment
public import PlasmaLean.Design.CircularMovingGraphRelStationaryMagnetic

/-! # Rotational stationarity of all homogeneous populations -/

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

variable {ρ : Measure Space} {m cap : ℝ} {ν f : Space → ℝ}

/-- One momentum ball containing all the charged and neutral laws, in keV/c. -/
def momentumCap : ℝ := 5000000

/-- Radial, nonnegative and measurable off zero, with at most inverse cube growth
on the ball containing the physical momenta. -/
def AngularRate (ν : Space → ℝ) : Prop :=
  IsRadialWeight ν ∧ ∃ M, AngleTest.Rate momentumCap M ν

/-- The Coulomb power law itself is allowed, with value zero at zero. -/
theorem AngularRate.inverse_cube {M : ℝ} (h : 0 ≤ M) :
    AngularRate (fun p => M / ‖p‖^3) :=
  ⟨fun e p => by simp, M, AngleTest.inverse_cube momentumCap h⟩

/-- The collisionless special case. -/
theorem AngularRate.zero : AngularRate (fun _ => 0) := by
  simpa using AngularRate.inverse_cube (le_refl (0:ℝ))

/-- Data for the simultaneous stationarity of the two rotational generators. -/
structure RotationLaw (ρ : Measure Space) (m : ℝ) : Prop where
  positive : 0 < m
  finite : IsFiniteMeasure ρ
  spherical : Spherical ρ
  supp : ∀ᵐ p ∂ρ, ‖p‖ < momentumCap
  moment : Integrable invSquare ρ

/-- A kinetic cutoff gives the support bound in physical momentum. -/
theorem rotation_law (hm : 0 < m) (fin : IsFiniteMeasure ρ)
    (sph : Spherical ρ) (hc : m + cap < momentumCap)
    (b : ∀ᵐ p ∂ρ, shellK m p ≤ cap) (ig : Integrable invSquare ρ) :
    RotationLaw ρ m := by
  refine ⟨hm,fin,sph,?_,ig⟩
  filter_upwards [b] with p hp
  exact lt_of_le_of_lt ((shell_bounds hm p).1.trans (add_le_add_right hp _)) hc

/-- Vanishing individual weak generators, with both integrability statements. -/
theorem RotationLaw.stationary (l : RotationLaw ρ m) (q : ℝ) (B : Space)
    (r : AngularRate ν) (c : ContDiff ℝ 2 f) :
    (Integrable (magneticTest m q B f) ρ ∧ (∫ p, magneticTest m q B f p ∂ρ) = 0) ∧
    (Integrable (fun p => ν p * AngleTest.lap f p) ρ ∧
      (∫ p, ν p * AngleTest.lap f p ∂ρ) = 0) := by
  have := l.finite
  obtain ⟨rad,_,a⟩ := r
  exact ⟨l.spherical.magnetic (l.supp.mono fun _ hp => hp.le) l.positive q B c,
    l.spherical.angular_singular l.supp l.moment a rad c⟩

/-- Magnetic and angular terms in the weak homogeneous equation. -/
def rotationTest (m q : ℝ) (B : Space) (ν f : Space → ℝ) (p : Space) : ℝ :=
  magneticTest m q B f p + ν p * AngleTest.lap f p

/-- The combined operator integrates to zero. -/
theorem RotationLaw.combined (l : RotationLaw ρ m) (q : ℝ) (B : Space)
    (r : AngularRate ν) (c : ContDiff ℝ 2 f) :
    Integrable (rotationTest m q B ν f) ρ ∧ (∫ p, rotationTest m q B ν f p ∂ρ) = 0 := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := l.stationary q B r c
  refine ⟨i.add j,?_⟩
  unfold rotationTest
  rw [integral_add i j,a,b,add_zero]

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- Both surviving fuels, including the non-Maxwellian depletion factors. -/
theorem fuel_rotation (h : t ∈ Icc (0:ℝ) 10) :
    RotationLaw (z.deuterons t) Collision.D ∧
    RotationLaw (z.tritons t) Collision.T := by
  obtain ⟨d,v⟩ := fuel_laws a.ht z.d h
  have md := (z.d.du t h).1
  have mv := (z.d.dv t h).1
  have mass := Collision.masses.2.2.1.2
  unfold Collision.M at mass
  constructor
  · exact rotation_law Collision.positive.1 d.finite d.spherical
      (cap := 200) (by unfold momentumCap; linarith only [mass,Collision.positive.2.1])
      (survivorLaw_support a.ht (by norm_num [Bosch.D]) Collision.masses.1 md)
      (invSquare_survivor a.ht _ md (z.d.fraction h))
  · exact rotation_law Collision.positive.2.1 v.finite v.spherical
      (cap := 200) (by unfold momentumCap; linarith only [mass,Collision.positive.1])
      (survivorLaw_support a.ht (by norm_num [Bosch.Tm]) Collision.masses.2.1 mv)
      (invSquare_survivor a.ht _ mv (z.d.flip.fraction h))

/-- Both calibrated thermal populations with the actual ash abundance. -/
theorem profile_rotation (h : t ∈ Icc (0:ℝ) 10) :
    RotationLaw (z.slow t) Collision.A ∧
    RotationLaw (z.electrons h) (restEnergy Bosch.electron) := by
  obtain ⟨ash,e⟩ := z.profile_laws h
  constructor
  · refine rotation_law Collision.positive.2.2.1 ash.finite ash.spherical (cap := 100)
      (by unfold momentumCap; linarith only [Collision.masses.2.2.2.1.2]) ?_
      ((invSquare_profile a.p.ash).smul_measure ENNReal.ofReal_ne_top)
    exact Measure.ae_smul_measure (a.p.ash.support.mono fun _ hp => hp.2) _
  · exact rotation_law (by linarith only [mass_bounds.1]) e.finite e.spherical (cap := 55)
      (by unfold momentumCap; linarith only [mass_bounds.2.1])
      ((z.control.profile h).support.mono fun _ hp => hp.2)
      (invSquare_profile (z.control.profile h))

/-- The fast product and neutron inventories, with no absolute continuity
requirement. The neutron equation uses zero charge and zero angular rate. -/
theorem product_rotation (h : t ∈ Icc (0:ℝ) 10) :
    RotationLaw (z.helium t) Collision.A ∧
    RotationLaw (z.neutral t) Collision.N := by
  obtain ⟨alpha,n⟩ := product_support a.ht z.d t
  have fast := z.fast_law h
  have := fast.finite
  have fin : IsFiniteMeasure (z.neutral t) := (populations z.d).2.2.1 t
  constructor
  · refine rotation_law Collision.positive.2.2.1 fast.finite fast.spherical (cap := 6100)
      (by unfold momentumCap; linarith only [Collision.masses.2.2.2.1.2])
      (alpha.mono fun _ hp => hp.2.le) (invSquare_gap Collision.positive.2.2.1 ?_)
    exact alpha.mono fun _ hp => (by norm_num : (1:ℝ) ≤ 1700).trans hp.1.le
  · refine rotation_law Collision.positive.2.2.2 fin
      (fun e => (product_radial a.ht z.d e t).2) (cap := 16290)
      (by unfold momentumCap; linarith only [Collision.masses.2.2.2.2.2])
      (n.mono fun _ hp => hp.2.le) (invSquare_gap Collision.positive.2.2.2 ?_)
    exact n.mono fun _ hp => (by norm_num : (1:ℝ) ≤ 11489).trans hp.1.le

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
