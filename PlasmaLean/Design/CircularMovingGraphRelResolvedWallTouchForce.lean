/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBounds

/-! # Quench streaming in the normal direction without neglecting the fields -/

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

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

theorem Derivatives.drift (k : Derivatives ζ φ B) (a : Rate y i α)
    (ha : 0 < α) (hp : 0 < P) (hm : 0 ≤ M) (h : ‖z.2.2‖ ≤ P) (m : ‖lorentz y i z‖ ≤ M) :
    |(corrected y i φ α α⁻¹ P).2.1 z| ≤ driftCap i P M B * α⁻¹ := by
  have := light_pos
  have := SI.rest_pos i
  have := gain_pos ha
  have := zero_lt_one.trans_le k.one
  by_cases e : z.2.2 = 0
  · rw [at_zero _ _ _ _ _ _ _ e,abs_zero,driftCap]
    positivity
  refine (drift_bound y i k.chart ha (inv_pos.mpr ha) hp z h (a _ e)).trans ?_
  have g := k.grad z.2.1
  have q := k.hess z.2.1
  calc
    _ ≤ α⁻¹ * (SI.light / SI.rest i) * B +
        gain α * (P ^ 3 * SI.light * B + 5 * P ^ 2 * B * M) := by gcongr
    _ = driftCap i P M B * α⁻¹ := by rw [driftCap,gain]; ring

theorem Derivatives.work_cap (k : Derivatives ζ φ B) (y : SI.System W) (i : Fin 4)
    (ha : 0 < α) (hp : 0 < P) (h : ‖z.2.2‖ ≤ P) :
    work i φ (corrected y i φ α α⁻¹ P) z ∈
      Icc 0 (offset P * B * (B * SI.light) * α⁻¹) := by
  have v := k.value y i ha hp z
  constructor
  · rw [work_eq _ _ _ _ _ hp h]
    exact mul_nonneg (inv_pos.mpr ha).le
      (mul_nonneg (amplitude_nonneg i _ (inv_pos.mpr ha)) (sq_nonneg _))
  refine (le_abs_self _).trans ?_
  rw [work, abs_mul, mul_right_comm (offset P * B)]
  exact mul_le_mul v (normal_bound i k.grad z) (abs_nonneg _) ((abs_nonneg _).trans v)

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
