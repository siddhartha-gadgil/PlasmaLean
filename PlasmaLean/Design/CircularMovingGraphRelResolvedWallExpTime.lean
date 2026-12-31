/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpBound

/-! # Time discount on the stopped interval -/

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

open WallBirth
variable {d l : ℝ} {S : Set Space}


/-- A unit reward is due even for an arrival at the last instant. -/
def timeFactor (l t : ℝ) := Real.exp (-l / 2 + (-l / 20) * t)

def barrierExp (l : ℝ) (χ : Space → ℝ) (v : ℝ × Space) := timeFactor l v.1 * rising l χ v.2

theorem timeFactor_smooth (l : ℝ) : ContDiff ℝ ∞ (fun t => 2 * timeFactor l t) := by
  unfold timeFactor
  fun_prop

theorem timeFactor_deriv (l t : ℝ) :
    deriv (fun t => 2 * timeFactor l t) t = -(l / 20) * (2 * timeFactor l t) := by
  have h := (((hasDerivAt_id' t).const_mul (-l / 20)).const_add (-l / 2)).exp
  unfold timeFactor
  rw [(h.const_mul 2).deriv]
  ring

theorem barrierExp_pos (l : ℝ) (χ : Space → ℝ) (v : ℝ × Space) :
    0 < barrierExp l χ v :=
  mul_pos (Real.exp_pos _) (rising_pos _ _ _)

theorem barrierExp_cont (s : ContDiff ℝ ∞ χ) (l : ℝ) : Continuous (barrierExp l χ) := by
  unfold barrierExp
  exact Continuous.mul (by unfold timeFactor; fun_prop)
    ((rising_smooth s l).continuous.comp continuous_snd)

theorem barrierExp_wall {t : ℝ} (ht : t ≤ 10) (hl : 0 ≤ l) (a : χ x = 1) :
    1 ≤ barrierExp l χ (t, x) := by
  unfold barrierExp timeFactor rising
  rw [← Real.exp_add, Real.one_le_exp_iff]
  dsimp
  rw [a]
  linarith only [mul_le_mul_of_nonneg_left ht hl]

theorem barrierExp_base {t : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (a : χ x = 0) :
    barrierExp l χ (t, x) ≤ Real.exp (-l / 2) := by
  unfold barrierExp timeFactor rising
  rw [← Real.exp_add, Real.exp_le_exp]
  dsimp
  rw [a]
  linarith only [mul_nonneg hl ht]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
