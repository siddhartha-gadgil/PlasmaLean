/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryStress

/-! # Local source energy at every time of the controlled pulse -/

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

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- The energy ledger's thermal inventory equals the sum of the four
physical kinetic energy tests on the corresponding momentum measures. -/
theorem thermal_moment (h : t ∈ Icc (0:ℝ) 10) :
    (∫ p, shellK Collision.D p ∂z.deuterons t) +
    (∫ p, shellK Collision.T p ∂z.tritons t) +
    (∫ p, shellK Collision.A p ∂z.slow t) +
    (∫ p, shellK (restEnergy Bosch.electron) p ∂z.electronFlow t) = z.thermal t := by
  have d : (∫ p, shellK Collision.D p ∂z.deuterons t) =
      Burn.fuelEnergy (law a.ht) (fuelK Bosch.D a.θ) z.u t :=
    (survivor_readout a.ht (by norm_num [Bosch.D]) Collision.masses.1
      (z.d.du t h).1 (z.d.fraction h)).2.1
  have tr : (∫ p, shellK Collision.T p ∂z.tritons t) =
      Burn.fuelEnergy (law a.ht) (fuelK Bosch.Tm a.θ) z.v t :=
    (survivor_readout a.ht (by norm_num [Bosch.Tm]) Collision.masses.2.1
      (z.d.dv t h).1 (z.d.flip.fraction h)).2.1
  have ash : (∫ p, shellK Collision.A p ∂z.slow t) = 22.5 * z.control.ash t := by
    have pos : 0 ≤ z.control.ash t := sub_nonneg.mpr (z.s.counts h).2.1
    rw [slow,integral_smul_measure,ENNReal.toReal_ofReal pos,smul_eq_mul,mul_comm]
    exact congrArg (· * z.control.ash t) ((a.p.ash.mean_eq id).symm.trans a.p.slow)
  have el : (∫ p, shellK (restEnergy Bosch.electron) p ∂z.electronFlow t) =
      z.control.k t := by
    rw [z.electronFlow_eq h]
    exact ((z.control.profile h).mean_eq id).symm.trans (z.control.values h).2.1
  rw [d,tr,ash,el]
  rfl

/-- The four thermal source moments recover the controller's thermal power.
Here the lost fuel energy appears with its actual sign. -/
theorem source_thermal (h : t ∈ Icc (0:ℝ) 10) :
    z.deuteronSource (shellK Collision.D) t +
    z.tritonSource (shellK Collision.T) t +
    z.slowSource (shellK Collision.A) t +
    z.electronSource (shellK (restEnergy Bosch.electron)) t =
      3 * z.s.energy t - z.loss t - z.control.B t - z.control.C t := by
  have d := z.deuteron_equation.closed h (shellK_smooth Collision.positive.1).continuous
  have tr := z.triton_equation.closed h (shellK_smooth Collision.positive.2.1).continuous
  have ash := z.slow_equation.closed h (shellK_smooth Collision.positive.2.2.1).continuous
  have el := z.electron_equation.closed h (shellK_smooth
    (by linarith only [mass_bounds.1] : 0 < restEnergy Bosch.electron)).continuous
  exact rate_eq h (((d.fun_add tr).fun_add ash).fun_add el) (z.book.thermal t h)
    (fun _ hs => z.thermal_moment hs)

/-- Actual fast inventory loss plus emission gives the fast energy source. -/
theorem source_fast_energy (h : t ∈ Icc (0:ℝ) 10) :
    z.fastSource (shellK Collision.A) t =
      (rates z.fit a.ht z.d).power t - 3 * z.s.energy t := by
  have d := z.fast_equation.closed h (shellK_smooth Collision.positive.2.2.1).continuous
  exact rate_eq h d (z.s.de t h).hasDerivWithinAt
    (fun _ hs => (alpha_moments z.fit a.ht z.d z.s hs).1)

/-- The instantaneous kinetic energy of escaping neutrons is accounted
for as an outgoing channel. -/
theorem source_neutron_energy (h : t ∈ Icc (0:ℝ) 10) :
    z.neutralSource (shellK Collision.N) t =
      Q * (rates z.fit a.ht z.d).rate t + z.loss t - (rates z.fit a.ht z.d).power t := by
  let r := rates z.fit a.ht z.d
  have L : ContinuousOn z.loss (Icc (0:ℝ) 10) :=
    z.d.continuous_spent (incidentK_measurable _) (incidentK_bound _)
  have c : ContinuousOn (fun y => Q * r.rate y + z.loss y - r.power y) (Icc 0 10) :=
    ((continuousOn_const.mul r.cR).add L).sub r.cY
  have d := z.neutron_equation.closed h (shellK_smooth Collision.positive.2.2.2).continuous
  exact rate_eq h d (Burn.Depletion.prefix_deriv c h)
    (fun _ hs => neutron_moment z.fit a.ht z.d hs)

/-- Instantaneous physical energy balance for all six local kinetic sources.
The neutral product, radiation and cooling are explicit. The energy per
reaction uses the rest mass difference Q. -/
theorem source_energy (h : t ∈ Icc (0:ℝ) 10) :
    z.deuteronSource (shellK Collision.D) t +
    z.tritonSource (shellK Collision.T) t +
    z.slowSource (shellK Collision.A) t +
    z.electronSource (shellK (restEnergy Bosch.electron)) t +
    z.fastSource (shellK Collision.A) t +
    z.neutralSource (shellK Collision.N) t + z.control.B t + z.control.C t =
      Q * (rates z.fit a.ht z.d).rate t := by
  rw [z.source_thermal h,z.source_fast_energy h,z.source_neutron_energy h]
  ring

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
