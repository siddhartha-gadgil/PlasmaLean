/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroFinite

/-! # Field-sensitive excursion bounds for the kinetic path law -/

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

def advection (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (F : Space → Space)
    (z : Kinetic.State) :=
  ⟪SI.speed i z.2.2, residual y i z (_root_.gradient χ z.2.1) (F z.2.1)⟫ +
  Collar.coupling i * ⟪y.E z.1 z.2.1, F z.2.1⟫ +
  ⟪z.2.2, fderiv ℝ F z.2.1 (SI.speed i z.2.2)⟫

def radius (F : Space → Space) (z : Kinetic.State) :=
  |⟪z.2.2, F z.2.1⟫|

theorem endpoint (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (F : Space → Space)
    (z : Kinetic.State) :
    |(heightJet y i χ F).1 z - χ z.2.1| = radius F z := by
  simp [radius, heightJet, scalar, Magnetic.moment]

theorem magnetic (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (c : ContDiff ℝ ∞ χ) (f : ContDiff ℝ ∞ F) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, radius F z ≤ C)
    (l : 0 < L) (k : 0 < t) :
    Q.real (crosses χ (2 * C + L + t)) ≤
      (∫ z, |advection y i χ F z| ∂occupied D y i 0 10) / L +
      (∫ z, variance y i z (F z.2.1) ∂occupied D y i 0 10) / t ^ 2 := by
  have j := occupation o q (height_mem y i c f) c.continuous p (by
    simpa only [endpoint] using e) l k
  simpa only [drift, rate, advection] using j

theorem magnetic_group (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (c : ContDiff ℝ ∞ χ) (f : ContDiff ℝ ∞ F) (p : 0 ≤ C)
    (e : ∀ᵐ z ∂occupied D y i 0 10, radius F z ≤ C)
    (l : 0 ≤ L) (j : ∀ᵐ z ∂occupied D y i 0 10, |advection y i χ F z| ≤ L)
    (b : 0 ≤ B) (v : ∀ᵐ z ∂occupied D y i 0 10, |variance y i z (F z.2.1)| ≤ B)
    (g : ∀ t : I, MeasurableSet[available t] G) (k : 0 < t) :
    (Q.restrict G).real (crosses χ (2 * C + 10 * L + t)) * t ^ 2 ≤
      Q.real G * (10 * B) := by
  apply finite o q (height_mem y i c f) c.continuous p _ l _ b _ g k
  · simpa only [endpoint] using e
  · simpa only [drift, advection] using j
  simpa only [rate] using v

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
