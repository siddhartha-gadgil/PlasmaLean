/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunchBudget

/-! # Directional alpha averages on the physical accepted product law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Laboratory alpha kinetic energy from the boosted outgoing momentum. -/
def alphaEnergy (θ : ℝ) (p : Space × Space) (v : Space) :=
  let f := Collision.labFrame (momenta θ p)
  let w := Collision.kstar f.W • v
  Collision.H Collision.A (f.momentum (Collision.h f.W) w) - Collision.A

variable {θ c : ℝ} {p : Space × Space}

/-- Agreement of both directional energy and clipped mean on each actual event. -/
theorem alpha_birth (pt : 0 < θ) (nz : kernel c θ p ≠ 0) :
    ∃ i : Collision.Incident, i.Accepted ∧ momenta θ p = (i.pD,i.pT) ∧
      H θ p = i.alphaMean ∧ alphaEnergy θ p = i.alphaK := by
  obtain ⟨i,a,e,r⟩ := (H_active pt nz).1
  refine ⟨i,a,e,r,?_⟩
  have f : Collision.labFrame (momenta θ p) = i.frame := by
    rw [e]
    exact Collision.Frame.eq_of_lab _ _ rfl i.lab_eq.symm
  funext v
  rw [alphaEnergy,f]
  rfl

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {ω : Y → Space}

/-- Every centred unit direction law gives the clipped mean on active pairs. -/
theorem directional_mean (pt : 0 < θ) (nz : kernel c θ p ≠ 0)
    (j : Integrable ω ν) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0) :
    (∫ y, alphaEnergy θ p (ω y) ∂ν) = H θ p := by
  obtain ⟨i,a,_,e,r⟩ := alpha_birth pt nz
  rw [r,e]
  exact i.mean_identity a j unit zero

/-- Any test of the directional mean agrees with the clipped observable when
weighted by the physical kernel, including on inactive pairs. -/
theorem directional_test (c : ℝ) (pt : 0 < θ) (j : Integrable ω ν)
    (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0)
    (g : ℝ → ℝ) (p : Space × Space) :
    kernel c θ p*g ((∫ y, alphaEnergy θ p (ω y) ∂ν)-3500) = kernel c θ p*g (ξ θ p) := by
  by_cases nz : kernel c θ p = 0
  · rw [nz,zero_mul,zero_mul]
  rw [directional_mean pt nz j unit zero,ξ]

/-- Both budget tests apply directly to the physical conditional mean.
The second test squares after the angular average. -/
theorem directional_budget (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
    (j : Integrable ω ν) (unit : ∀ᵐ y ∂ν, ‖ω y‖ = 1) (zero : (∫ y, ω y ∂ν) = 0) :
    let μ := (law ht).prod (law ht)
    let a := fun p => (∫ y, alphaEnergy θ p (ω y) ∂ν)-3500
    (∫ p, kernel c θ p*a p ∂μ) ≤ 90*(∫ p, kernel c θ p ∂μ) ∧
    (∫ p, kernel c θ p*(a p-pivot θ)^2 ∂μ) ≤ 350*(∫ p, kernel c θ p ∂μ) := by
  have pt : 0 < θ := by linarith only [ht.1]
  obtain ⟨l,u⟩ := alpha_budget hc ht
  exact ⟨(integral_congr_ae (ae_of_all _ (directional_test c pt j unit zero id))).trans_le l,
    (integral_congr_ae (ae_of_all _
      (directional_test c pt j unit zero (fun r => (r-pivot θ)^2)))).trans_le u⟩

/-- Joint measurability of the lab kinetic energy on all incident pairs and directions. -/
theorem alphaEnergy_measurable (θ : ℝ) :
    Measurable (Function.uncurry (alphaEnergy θ)) := by
  unfold Function.uncurry alphaEnergy Collision.Frame.momentum Collision.Frame.coeff
    Collision.Frame.shift Collision.labFrame Collision.Frame.fromLab
    Collision.kstar Collision.h momenta scaled Collision.H
  dsimp only
  fun_prop

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
