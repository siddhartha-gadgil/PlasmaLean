/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitLab

/-! # Measurability and bounds for variable momentum observables -/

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

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {ψ : X → Flight.Species.Momentum → ℝ} {φ : Flight.Species.Momentum → ℝ}
    {u : X → Mild.Cell} {R : ℝ}

namespace LabTest

/-- Measurability of testing a variable L¹ state. Approximate that state by
simple functions, so no common pointwise choice of momentum representatives
is required. -/
theorem measured (h : LabTest σ ψ) (j : AEStronglyMeasurable u σ) (r : ℝ) :
    AEStronglyMeasurable (fun x => integralTest (crop r (ψ x)) (u x)) σ := by
  let A : Mild.Cell → X → ℝ := fun v x => integralTest (crop r (ψ x)) v
  have m (v : Mild.Cell) : Measurable (A v) := by
    have g : StronglyMeasurable (Function.uncurry
        (fun x y => v y * crop r (ψ x) y)) :=
      (((Lp.stronglyMeasurable v).measurable.comp measurable_snd).mul
        (h.crop_joint r)).stronglyMeasurable
    exact (g.integral_prod_right (ν := μ)).measurable
  have k := j.stronglyMeasurable_mk
  have b : Measurable (fun x => A (j.mk u x) x) := by
    refine measurable_of_tendsto_metrizable
      (fun n => (k.approx n).measurable_bind A m) (tendsto_pi_nhds.mpr fun x => ?_)
    exact ((h.crop_cont r x).tendsto _).comp (k.tendsto_approx x)
  exact b.aestronglyMeasurable.congr (j.ae_eq_mk.symm.mono fun x e =>
    congrArg (fun v => A v x) e)

/-- Removal of the restriction is valid on stopped states. -/
theorem measured_stop (h : LabTest σ ψ) (j : AEStronglyMeasurable u σ)
    (a : ∀ᵐ x ∂σ, ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) R → u x y = 0) :
    AEStronglyMeasurable (fun x => integralTest (ψ x) (u x)) σ := by
  refine (h.measured j R).congr ?_
  filter_upwards [a] with x l
  apply integral_congr_ae
  filter_upwards [l] with y e
  by_cases w : y.2 ∈ closedBall (0:Space) R
  · rw [crop,indicator_of_mem (show y ∈ allSlots R from ⟨mem_univ _,w⟩)]
  · simp [e w]

end LabTest

/-- Uniform momentum majorant from the density ceiling and stop, with no
assumption about the behavior of the test at larger momenta. -/
theorem integralTest_bound {v : Mild.Cell} {M C : ℝ} (d : Box M v)
    (a : ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) R → v y = 0)
    (b : ∀ y ∈ allSlots R, ‖φ y‖ ≤ C) :
    ‖integralTest φ v‖ ≤ μ.real (allSlots R) * (M*C) := by
  have m : MeasurableSet (allSlots R) := MeasurableSet.univ.prod measurableSet_closedBall
  have i : Integrable ((allSlots R).indicator (fun _ => M*C)) μ :=
    (integrable_indicator_iff m).mpr (integrableOn_const (allSlots_finite R))
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator m]
  refine norm_integral_le_of_norm_le i ?_
  filter_upwards [a,d] with y e g
  by_cases w : y.2 ∈ closedBall (0:Space) R
  · have l : y ∈ allSlots R := ⟨mem_univ _,w⟩
    rw [indicator_of_mem l,norm_mul,Real.norm_of_nonneg g.1]
    exact mul_le_mul g.2 (b y l) (norm_nonneg _) (g.1.trans g.2)
  · have l : y ∉ allSlots R := fun j => w j.2
    rw [indicator_of_notMem l,e w,zero_mul,norm_zero]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
