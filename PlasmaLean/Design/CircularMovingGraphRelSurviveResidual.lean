/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSurviveLaunch
public import PlasmaLean.Design.CircularMovingGraphRelLedgerFuel

/-! # Exact survivor pressure and both individual particle stocks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {θ c q t : ℝ} {u v : ℝ → Space → ℝ}
    (ht : θ ∈ Icc (15:ℝ) 15.01)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

/-- The bounded pressure extensions give exactly the original loss power
at every time, since the two integrands agree event by event. -/
theorem pressure_power (q c : ℝ) (u v : ℝ → Space → ℝ) :
    spent (law ht) (law ht) q (kernel c θ) u v
        (fun p => fuelU Bosch.D θ p.1+fuelU Bosch.Tm θ p.2) =
      spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ) := by
  funext r
  unfold spent
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases z : kernel c θ p = 0
  · simp only [z,zero_mul,mul_zero]
  simp only [incident_on (by linarith only [ht.1]) z]

include d

/-- Exact pressure balance over each pulse prefix, including the launch time. -/
theorem fuel_residual (h : t ∈ Icc (0:ℝ) 10) :
    survivorU ht u v t = launchFuel ht -
      ∫ s in (0:ℝ)..t, spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ) s := by
  have e := d.fuel_prefix (fuelU_measurable Bosch.D θ) (fuelU_measurable Bosch.Tm θ)
    (fuelU_bound Collision.masses.1 θ) (fuelU_bound Collision.masses.2.1 θ) h
  rw [pressure_power ht] at e
  refine e.trans ?_
  simp only [fuelEnergy,launchFuel,d.init₁,d.init₂,mul_one]
  ring

/-- The derivative uses exactly the same physical pressure loss power. -/
theorem pressure_deriv (h : t ∈ Ioo (0:ℝ) 10) :
    HasDerivAt (survivorU ht u v)
      (-spent (law ht) (law ht) q (kernel c θ) u v (incidentU θ) t) t := by
  rw [← pressure_power ht]
  exact d.fuel_deriv (fuelU_measurable Bosch.D θ) (fuelU_measurable Bosch.Tm θ)
    (fuelU_bound Collision.masses.1 θ) (fuelU_bound Collision.masses.2.1 θ) h

/-- Each event removes exactly one ion of each fuel species. -/
theorem fuel_counts (h : t ∈ Icc (0:ℝ) 10) :
    let b := ∫ s in (0:ℝ)..t, eventRate (law ht) (law ht) q (kernel c θ) u v s
    fuelCount ht u t = 1/2-b ∧ fuelCount ht v t = 1/2-b := by
  have z (x : Space) : ‖(fun _ : Space => (0:ℝ)) x‖ ≤ 200 := by norm_num
  have a (x : Space) : ‖(fun _ : Space => (1:ℝ)) x‖ ≤ 200 := by norm_num
  constructor
  · simpa only [fuelEnergy,fuelCount,spent,eventRate,zero_add,add_zero,mul_zero,zero_mul,
      one_mul,integral_zero,zero_div,d.init₁,integral_const,probReal_univ,one_smul] using
      d.fuel_prefix measurable_const measurable_const a z h
  · simpa only [fuelEnergy,fuelCount,spent,eventRate,zero_add,add_zero,mul_zero,zero_mul,
      one_mul,integral_zero,zero_div,d.init₂,integral_const,probReal_univ,one_smul] using
      d.fuel_prefix measurable_const measurable_const z a h

/-- Both fuel stocks on the entire physical pulse. -/
theorem count_bounds (hc : c ∈ Icc 52000 52002) (h : t ∈ Icc (0:ℝ) 10) :
    fuelCount ht u t ∈ Ioc (0.4348:ℝ) 0.5 ∧ fuelCount ht v t ∈ Ioc (0.4348:ℝ) 0.5 := by
  have a := burn_lt hc ht d h
  have b := intervalIntegral.integral_nonneg (μ := volume) h.1
    (fun s hs => ((by norm_num : (0:ℝ) ≤ 0.0037).trans
      (intensity hc ht d (Icc_subset_Icc_right h.2 hs)).1.le))
  obtain ⟨l,r⟩ := fuel_counts ht d h
  rw [l,r,and_self]
  constructor <;> linarith only [a,b]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
