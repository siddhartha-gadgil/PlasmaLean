/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftCompensator

/-! # Pathwise error when recovering spatial coordinates -/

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
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

def offset (P : ℝ) := SI.light / 2 * (2 * P) ^ 3

def driftPrice (i : Fin 4) (P M : ℝ) := SI.light / SI.rest i + SI.light / 2 * (5 * P ^ 2 * M)

def allowance (i : Fin 4) (P M : ℝ) := 2 * offset P + 10 * driftPrice i P M

theorem driftPrice_nonneg (i : Fin 4) (P : ℝ) (hm : 0 ≤ M) : 0 ≤ driftPrice i P M := by
  unfold driftPrice
  have := light_pos
  have := SI.rest_pos i
  positivity

theorem tracer_value (y : SI.System W) (i : Fin 4) (ha : 0 < α) (hp : 0 < P)
    (j : Fin 3) (z : Kinetic.State) :
    |(tracer y i α α⁻¹ P j).1 z - coord j z.2.1| ≤ offset P * α⁻¹ := by
  refine (value_bound y i _ (inv_pos.mpr ha) ha hp z).trans ?_
  rw [(coord j).fderiv]
  have := gain_pos ha
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coord_le j)
    (by positivity : 0 ≤ (2 * P) ^ 3)) this.le).trans_eq ?_
  unfold gain offset
  ring

theorem tracer_drift (j : Fin 3) (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (hm : 0 ≤ M) (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) (m : ‖lorentz y i z‖ ≤ M) :
    |(tracer y i α α⁻¹ P j).2.1 z| ≤ driftPrice i P M * α⁻¹ := by
  by_cases e : z.2.2 = 0
  · rw [tracer, at_zero y i _ _ _ _ _ e, abs_zero]
    exact mul_nonneg (driftPrice_nonneg _ _ hm) (inv_pos.mpr ha).le
  refine (drift_bound y i (coord j).contDiff ha (inv_pos.mpr ha) hp z h (a _ e)).trans ?_
  have k : fderiv ℝ (coord j) = fun _ => coord j := funext fun _ => (coord j).fderiv
  rw [k, fderiv_const_apply, norm_zero, mul_zero, zero_add]
  have := light_pos
  have := SI.rest_pos i
  have := gain_pos ha
  calc
    _ ≤ α⁻¹ * (SI.light / SI.rest i) * 1 + gain α * (5 * P ^ 2 * 1 * M) := by
      have := coord_le j
      gcongr
    _ = _ := by unfold gain driftPrice; ring

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
