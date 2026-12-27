/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedgerNeutron


/-! # Kinetic inventory derivative and actual neutron rate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ω : Z → Space} {q t : ℝ} {u v : ℝ → Space → ℝ}
    {ht : θ ∈ Icc (15:ℝ) 15.01}

def fuelStock (ht : θ ∈ Icc (15:ℝ) 15.01) (u v : ℝ → Space → ℝ) (t : ℝ) :=
  fuelEnergy (law ht) (fuelK Bosch.D θ) u t + fuelEnergy (law ht) (fuelK Bosch.Tm θ) v t

variable (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
include d

theorem fuel_rate (h : t ∈ Icc (0:ℝ) 10) :
    HasDerivWithinAt (fuelStock ht u v)
      (-spent (law ht) (law ht) q (kernel c θ) u v (incidentK θ) t) (Icc 0 10) t :=
  d.fuel_closed (fuelK_measurable _ _) (fuelK_measurable _ _)
    (fuelK_bound Collision.masses.1 θ) (fuelK_bound Collision.masses.2.1 θ) h

theorem neutron_rate (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1)
    (zero : (∫ y, ω y ∂ν) = 0) (h : t ∈ Icc (0:ℝ) 10) :
    let F := spent (law ht) (law ht) q (kernel c θ) u v
    F (neutronMean θ ν ω) t =
      Q * eventRate (law ht) (law ht) q (kernel c θ) u v t +
      F (incidentK θ) t - F (H θ) t := by
  let e := events (kernel c θ) u v t
  let μ := (law ht).prod (law ht)
  have j := power_int d (incidentK_measurable θ) (fun p _ => incidentK_bound θ p) h
  have a := power_int d (H_measurable θ) (B := 3900) (fun p _ => by
    rw [Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 3560).trans (H_range θ p).1)]
    exact (H_range θ p).2) h
  have i := (event_data d h).1.const_mul Q
  have eq : (∫ p, neutronMean θ ν ω p * e p ∂μ) =
      ∫ p, Q * e p + incidentK θ p * e p - H θ p * e p ∂μ := by
    apply integral_congr_ae
    filter_upwards with p
    by_cases z : kernel c θ p = 0
    · simp [e,events,z]
    rw [neutron_mean (by linarith [ht.1]) z m unit zero]
    ring
  have ij : Integrable (fun p => Q * e p + incidentK θ p * e p) μ := i.add j
  rw [integral_sub ij a,integral_add i j,integral_const_mul] at eq
  change q/4 * (∫ p, neutronMean θ ν ω p * e p ∂μ) =
    Q * (q/4 * ∫ p, e p ∂μ) + q/4 * (∫ p, incidentK θ p * e p ∂μ) -
    q/4 * ∫ p, H θ p * e p ∂μ
  rw [eq]
  ring

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
