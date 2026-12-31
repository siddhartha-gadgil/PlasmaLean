/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalTime

/-! # Kinetic energy at the first physical contact, in joules -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

/-- Kinetic energy carried into a closed target by one record at its
first contact during its lifetime. Nonvisitors contribute zero. -/
def firstEnergy (i : Fin 4) (U : Set Space) : Book → ℝ :=
  (visitors U).indicator (fun z => particleEnergy i z (firstTime U z))

theorem joules_nonneg (i : Fin 4) (U : Set Space) (z : Book) :
    0 ≤ firstEnergy i U z :=
  indicator_nonneg (fun _ _ => Gross.Cone.kinetic_nonneg _ _) _

theorem kinetic_upper (i : Fin 4) (p : Space) :
    SI.kinetic i p ≤ Fusion.keV * ‖p‖ := by
  have m := SI.rest_pos i
  unfold SI.kinetic Capped.labWeight Capped.shellEnergy
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (by norm_num [Fusion.keV])
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [norm_nonneg p]⟩

theorem measurable_firstEnergy (q : Process D y i Q) (o : IsClosed U) :
    AEMeasurable (firstEnergy i U) Q := by
  have k : Continuous (SI.kinetic i) := by
    unfold SI.kinetic Capped.labWeight Capped.shellEnergy
    fun_prop
  have j := recovered_meas.comp_aemeasurable (aemeasurable_id.prodMk (first_meas q o))
  exact (k.measurable.comp_aemeasurable j.snd.snd).indicator₀ (visitors_meas q o)

theorem energy_le (q : Process D y i Q) (o : IsClosed U) :
    ∀ᵐ z ∂Q, firstEnergy i U z ≤ Fusion.keV * (y.u i).R := by
  filter_upwards [q.histories] with z j
  by_cases h : z ∈ visitors U
  · have l := (first_mem o j.1 h).1
    have v := mem_closedBall_zero_iff.mp (j.2.2.2.2.2.1 _ l).2.2
    rw [firstEnergy, indicator_of_mem h]
    exact (kinetic_upper _ _).trans (mul_le_mul_of_nonneg_left v (by norm_num [Fusion.keV]))
  rw [firstEnergy, indicator_of_notMem h]
  have m := mem_closedBall_zero_iff.mp (j.2.2.2.2.2.1 0 (by norm_num [I])).2.2
  exact mul_nonneg (by norm_num [Fusion.keV]) ((norm_nonneg _).trans m)

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
