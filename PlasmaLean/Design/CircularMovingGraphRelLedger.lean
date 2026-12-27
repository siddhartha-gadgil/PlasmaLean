/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedgerBook


/-! # Homogeneous physical balance for the reacting cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal Interval

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {r : Rates} {θ q c : ℝ} {u v : ℝ → Space → ℝ}
    {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ω : Z → Space} {ht : θ ∈ Icc (15:ℝ) 15.01} {e B C : ℝ → ℝ}

/-- The neutron observable uses the same incoming pair kernel and direction
law as alpha production. Only the physical mass defect enters the total
derivative. The separate event count is available through Book.split. -/
theorem ledger (s : Stocks r)
    (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
    (rate : ∀ t ∈ Icc (0:ℝ) 10,
      r.rate t = eventRate (law ht) (law ht) q (kernel c θ) u v t)
    (power : ∀ t ∈ Icc (0:ℝ) 10,
      r.power t = spent (law ht) (law ht) q (kernel c θ) u v (H θ) t)
    (m : Measurable ω) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0)
    (electron : ∀ t ∈ Icc 0 10,
      HasDerivWithinAt e (3*s.energy t - 22.5*(3*s.fast t) - B t - C t) (Icc 0 10) t)
    (cB : ContinuousOn B (Icc 0 10)) (cC : ContinuousOn C (Icc 0 10)) :
    let F := spent (law ht) (law ht) q (kernel c θ) u v
    Book s (fuelStock ht u v) e (F (neutronMean θ ν ω)) (F (incidentK θ)) B C := by
  exact book_of_rates s (fun _ h => fuel_rate d h)
    (fun t h => by rw [rate t h,power t h]; exact neutron_rate d m unit zero h)
    (d.continuous_spent (incidentK_measurable θ) (incidentK_bound θ)) electron
    (cB.intervalIntegrable_of_Icc d.duration.1) (cC.intervalIntegrable_of_Icc d.duration.1)

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
