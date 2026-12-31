/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroOccupation

/-! # A first-excursion estimate for a group chosen at birth -/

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

open Bath.Burn.Retain

variable {G A : Set Book} {u : Jet Kinetic.State} {C B t : ℝ}

/-- A uniform drift bound is required only on occupation. -/
theorem along_bound (o : Cuts.Regular D) (q : Process D y i Q)
    (h : u ∈ tests y i) (k : 0 ≤ L)
    (v : ∀ᵐ z ∂occupied D y i 0 10, |u.2.1 z| ≤ L) :
    ∀ᵐ z ∂Q, ∀ a : I, |along u.2.1 0 a z| ≤ 10 * L := by
  have n : ∀ᵐ z ∂occupied D y i 0 10, |‖u.2.1 z‖| ≤ L := by
    simpa only [Real.norm_eq_abs, abs_abs] using v
  filter_upwards [interval_error o q k n, integrated_allowance o q h] with z b j a
  refine (j a).trans ?_
  rw [Process.allowance, zero_add]
  exact (le_abs_self _).trans b

theorem finite (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (h : u ∈ tests y i) (c : Continuous χ) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, |u.1 z - χ z.2.1| ≤ C)
    (l : 0 ≤ L) (j : ∀ᵐ z ∂occupied D y i 0 10, |u.2.1 z| ≤ L)
    (b : 0 ≤ B) (v : ∀ᵐ z ∂occupied D y i 0 10, |rateCov y i u u z| ≤ B)
    (g : ∀ t : I, MeasurableSet[available t] G) (k : 0 < t) :
    (Q.restrict G).real (crosses χ (2 * C + 10 * L + t)) * t ^ 2 ≤
      Q.real G * (10 * B) :=
  (first_excursion o q h c p e g
    (ae_restrict_of_ae (along_bound o q.toProcess h l j)) k).trans (noise_price o q h g b v)

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
