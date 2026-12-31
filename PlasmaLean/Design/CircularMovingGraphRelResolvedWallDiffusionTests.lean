/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionIntegral

/-! # An arbitrarily small drift slack under the measured support bound -/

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
variable {d : ℝ} {S : Set Space}

def TestBound (D : Set Space) (y : SI.System W) (i : Fin 4) (χ : Space → ℝ)
    (A B : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ u ∈ tests y i,
    (∀ z ∈ chamber D y i 0 10, |u.1 z - χ z.2.1| ≤ A) ∧
    (∫ z, |u.2.1 z| ∂occupied D y i 0 10) ≤ B + ε

theorem test_bound (b : Cuts.Regular D) (h : Support D y i P)
    (g : Localized χ S d) (ms : MeasurableSet S) (s : ContDiff ℝ ∞ χ)
    (a : Rate y i α) (hd : 0 < d) (ha : 0 < α) (hp : 0 < P) :
    TestBound D y i χ (gain α * endpoint P d) (gain α * localCost D y i S P d) := by
  intro ε e
  let H := (occupied D y i 0 10).real univ * remainder i d
  have pos : 0 ≤ H := mul_nonneg measureReal_nonneg (remainder_nonneg i hd)
  let r := ε / (H + 1)
  have pr : 0 < r := div_pos e (by positivity)
  have small : r * H ≤ ε := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    zero_le_one) pr.le).trans_eq (div_mul_cancel₀ ε (by positivity : H + 1 ≠ 0))
  refine ⟨_, corrected_mem y i s α pr P, fun z _ => difference y i g pr ha hp z, ?_⟩
  refine (integral_bound b h g ms s a hd ha hp pr).trans ?_
  rw [add_comm, mul_left_comm _ r]
  exact add_le_add le_rfl small

/-- A bound on the total residence time and force gives a bound on each strip. -/
theorem local_le (b : Cuts.Regular D) (hp : 0 < P) (hd : 0 < d)
    {T V : ℝ} (t : (occupied D y i 0 10).real univ ≤ T)
    (v : (∫ z, ‖lorentz y i z‖ ∂occupied D y i 0 10) ≤ V) (S : Set Space) :
    localCost D y i S P d ≤ streaming P d * T + forcing P d * V := by
  have := occupied_finite b y i 0 10
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((measureReal_mono (subset_univ _)).trans t)
      (streaming_nonneg hp d))
    (mul_le_mul_of_nonneg_left ((setIntegral_le_integral
      (WallBudget.acceleration_int b y i) (ae_of_all _ (fun _ => norm_nonneg _))).trans v)
        (forcing_nonneg P hd))

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
