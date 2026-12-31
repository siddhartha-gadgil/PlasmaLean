/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroDerivative

/-! # Magnetic excursion inequality with radial momentum dependence -/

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
namespace WallDiffusion.Gyro
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit Orbit.Magnetic
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {Q : Measure Book}
    {m r α M P d a L : ℝ} {p n b x : Space} {χ : Space → ℝ} {F : Space → Space}
    {z : Kinetic.State}

variable {f g : Space → ℝ} {X Y : Space → Space} {k s w : ℝ}
open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

theorem pair_estimate (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (h : ContDiff ℝ ∞ χ) (a : Radial f) (b : Radial g)
    (l : ContDiff ℝ ∞ X) (m : ContDiff ℝ ∞ Y) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |⟪z.2.2, vector f g X Y z⟫| ≤ C)
    (j : 0 < L) (v : 0 < t) :
    Q.real (crosses χ (2 * C + L + t)) ≤
      (∫ z, |remainder y i χ f g X Y z| ∂occupied D y i 0 10) / L +
      (∫ z, variance y i z (vector f g X Y z) ∂occupied D y i 0 10) / t ^ 2 := by
  have w := occupation o q (pair_mem y i h a b l m) h.continuous p (by
    simpa only [pair_read, add_sub_cancel_left] using e) j v
  simpa only [pair_drift, pair_covariance] using w

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
