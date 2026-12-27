/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitRegion

/-! # Testing momentum fibers against measurable space-time functions -/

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

/-- Momentum ball in all six species. -/
def allSlots (R : ℝ) : Set Flight.Species.Momentum :=
  univ ×ˢ closedBall (0:Space) R

/-- Closed momentum stops have finite product volume. -/
theorem allSlots_finite (R : ℝ) : μ (allSlots R) ≠ ⊤ := by
  rw [Flight.Species.μ,allSlots,Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_lt_top _ _).ne (isCompact_closedBall _ _).measure_lt_top.ne

/-- Space-time tests may grow at large momentum. A uniform bound on
each fixed momentum ball is only needed almost everywhere in the base. -/
structure LabTest (σ : Measure X) (ψ : X → Flight.Species.Momentum → ℝ) : Prop where
  joint : Measurable (Function.uncurry ψ)
  slot : ∀ (x : X) (i : Fin 6), Continuous (fun p => ψ x (i,p))
  localBound : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂σ, ∀ y ∈ allSlots r, ‖ψ x y‖ ≤ C

/-- A constant-in-base test can be arbitrary continuous in each species. -/
theorem LabTest.fixed (c : ∀ i, Continuous (fun p => φ (i,p))) :
    LabTest σ (fun _ => φ) := by
  have g : Continuous φ := continuous_prod_of_discrete_left.mpr c
  refine ⟨g.measurable.comp measurable_snd,fun _ => c,fun r => ?_⟩
  obtain ⟨C,b⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space) r)).exists_bound_of_continuousOn
    g.continuousOn
  exact ⟨max C 0,le_max_right _ _,ae_of_all _ fun _ y a => (b y a).trans (le_max_left _ _)⟩

/-- Bounded measurable multipliers define continuous functions on L¹. -/
theorem integralTest_lip (m : Measurable φ) {C : ℝ} (p : 0 ≤ C) (b : ∀ y, ‖φ y‖ ≤ C) :
    LipschitzWith ⟨C,p⟩ (integralTest φ) := by
  have i (v : Mild.Cell) : Integrable (fun y => v y * φ y) μ :=
    (L1.integrable_coeFn v).mul_bdd m.aestronglyMeasurable (ae_of_all _ b)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm,dist_eq_norm,integralTest,integralTest,← integral_sub (i v) (i w)]
  change _ ≤ C * ‖v - w‖
  rw [mul_comm,L1.norm_eq_integral_norm,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((L1.integrable_coeFn (v-w)).norm.mul_const C) ?_
  filter_upwards [Lp.coeFn_sub v w] with y e
  rw [e,Pi.sub_apply,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (b y) (norm_nonneg _)

/-- Only the restriction of the test to the chosen momentum stop matters. -/
def crop (R : ℝ) (φ : Flight.Species.Momentum → ℝ) := (allSlots R).indicator φ

/-- A joint measurable test is still measurable after restriction. -/
theorem LabTest.crop_joint (h : LabTest σ ψ) (r : ℝ) :
    Measurable (Function.uncurry (fun x => crop r (ψ x))) := by
  have m : MeasurableSet (allSlots r) := MeasurableSet.univ.prod measurableSet_closedBall
  exact h.joint.indicator (m.preimage measurable_snd)

/-- Testing against the restriction is continuous in the momentum density. -/
theorem LabTest.crop_cont (h : LabTest σ ψ) (r : ℝ) (x : X) :
    Continuous (integralTest (crop r (ψ x))) := by
  have c : Continuous (ψ x) := continuous_prod_of_discrete_left.mpr (h.slot x)
  obtain ⟨C,b⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space) r)).exists_bound_of_continuousOn
    c.continuousOn
  refine (integralTest_lip ((h.crop_joint r).of_uncurry_left (x := x))
    (le_max_right C 0) ?_).continuous
  intro y
  by_cases d : y ∈ allSlots r
  · rw [crop,indicator_of_mem d]
    exact (b y d).trans (le_max_left _ _)
  · simp only [crop,indicator_of_notMem d,norm_zero,le_max_right]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
