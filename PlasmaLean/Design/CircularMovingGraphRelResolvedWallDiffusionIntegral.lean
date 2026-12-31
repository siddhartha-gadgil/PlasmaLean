/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionStrip

/-! # The integrated angular corrector bound with a local force cost -/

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

theorem integral_bound (b : Cuts.Regular D) (h : Support D y i P)
    (g : Localized χ S d) (ms : MeasurableSet S) (s : ContDiff ℝ ∞ χ)
    (a : Rate y i α) (hd : 0 < d) (ha : 0 < α) (hp : 0 < P) (hr : 0 < r) :
    (∫ z, |(corrected y i χ α r P).2.1 z| ∂occupied D y i 0 10) ≤
      (occupied D y i 0 10).real univ * (r * remainder i d) +
        gain α * localCost D y i S P d := by
  have := occupied_finite b y i 0 10
  let μ := occupied D y i 0 10
  let F := fun z => streaming P d + forcing P d * ‖lorentz y i z‖
  have m := stripStates_meas ms
  have j := WallBudget.acceleration_int b y i
  have k : Integrable F μ := (integrable_const _).add (j.const_mul _)
  have v := Process.regularity b (corrected_mem y i s α hr P)
  have l := (k.indicator m).const_mul (gain α)
  refine (integral_mono_ae v.2.2.abs ((integrable_const (r * remainder i d)).add l)
    ?_).trans_eq ?_
  · filter_upwards [h] with z hz
    exact strip_bound g s a hd ha hp hr z hz
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) l, integral_const, smul_eq_mul,
    integral_const_mul, integral_indicator m]
  unfold F
  rw [integral_add (integrable_const _) (j.restrict.const_mul _),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  unfold localCost residence acceleration
  rw [mul_comm ((occupied D y i 0 10).real (stripStates S))]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
