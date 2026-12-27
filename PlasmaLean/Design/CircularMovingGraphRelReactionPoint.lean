/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionScore

/-! # Pointwise physical pressure observables on the accepted event window -/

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

open Flight.Species
open scoped ENNReal

open Collision

/-- Sum of the two actual incident pressure observables. -/
def lostU (z : Space × Space) := pressureTest D z.1 + pressureTest T z.2

/-- Mean birth kinetic energy of the alpha at the actual incoming momenta. -/
def bornK := observe alpha (kineticTest A)

/-- Mean birth pressure observable of the same alpha. -/
def bornU := observe alpha (pressureTest A)

/-- The true pressure observable is continuous on the physical shell. -/
theorem pressure_cont {m : ℝ} (h : 0 < m) : Continuous (pressureTest m) := by
  have b (x : Space) : 2 * (m + kineticTest m x) ≠ 0 := by
    rw [kineticTest,add_sub_cancel]
    exact (mul_pos (by norm_num) (Collision.H_pos h x)).ne'
  unfold pressureTest pressureAt
  have c : Continuous (kineticTest m) := by
    unfold kineticTest Collision.H
    fun_prop
  exact (c.mul (continuous_const.add c)).div
    (continuous_const.mul (continuous_const.add c)) b

/-- Continuity of all three pair tests for each physical reaction. -/
theorem tests_continuous : Continuous lostU ∧ Continuous bornK ∧ Continuous bornU := by
  have c : Continuous (kineticTest A) := by
    unfold kineticTest Collision.H
    fun_prop
  exact ⟨((pressure_cont positive.1).comp continuous_fst).add
    ((pressure_cont positive.2.1).comp continuous_snd),
    observe_continuous channels.1.continuous c,
    observe_continuous channels.1.continuous (pressure_cont positive.2.2.1)⟩

/-- The unrestricted pressure loss agrees with the normalized homogeneous
pair test after the known change from standardized to physical momenta. -/
theorem lostU_scaled {θ : ℝ} (t : 0 < θ) (z : Space × Space) :
    lostU (momenta θ z) = incidentU θ z := by
  have h (m : ℝ) (b : 0 < m) (x : Space) : kineticTest m (m • x) = Collision.K m x := by
    rw [kineticTest,Collision.H_scaled b,Collision.K,mul_sub,mul_one]
  rw [incident_pressure t,lostU]
  simp only [momenta,pressureTest,h D positive.1,h T positive.2.1]

/-- The local daughter means agree with the homogeneous directional
averages, using the same isotropic angular law and exact lab boost. -/
theorem born_scaled {θ c : ℝ} (t : 0 < θ) {z : Space × Space} (n : kernel c θ z ≠ 0) :
    bornK (momenta θ z) = Kernel.H θ z ∧
    bornU (momenta θ z) = hαU θ isotropic Subtype.val z := by
  have i : Integrable (fun d : Direction => (d : Space)) isotropic :=
    Integrable.of_bound measurable_subtypeVal.aestronglyMeasurable 1
      (isotropic_unit.mono fun _ l => l.le)
  refine ⟨directional_mean t n i isotropic_unit isotropic_center,?_⟩
  exact integral_congr_ae (isotropic_unit.mono fun _ b => (alphaU_bounds t n b).2.1.symm)

/-- These bounds hold for every accepted physical pair, without a Gaussian
assumption on the local fuel populations. -/
theorem accepted_moments {c : ℝ} {z : Space × Space} (n : accepted c z ≠ 0) :
    lostU z ∈ Icc (7.99:ℝ) 400 ∧ bornK z ∈ Icc (3560:ℝ) 3900 ∧
      bornU z ∈ Icc (3556/3560 * bornK z) (bornK z) := by
  have t : (0:ℝ) < 15 := by norm_num
  obtain ⟨v,rfl⟩ := momenta_onto t z
  rw [accepted_momenta c t] at n
  obtain ⟨e,g⟩ := born_scaled t n
  obtain ⟨a,b,d⟩ := incident_bounds t n
  rw [e,g,lostU_scaled t]
  exact ⟨⟨a,b.trans d⟩,H_range _ _,hαU_bounds t n measurable_subtypeVal
    isotropic_unit isotropic_center⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
