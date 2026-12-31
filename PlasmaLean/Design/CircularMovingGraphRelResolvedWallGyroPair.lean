/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroWeights
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroMagnetic

/-! # Two radial coefficients and two spatial vector fields -/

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

/-- A radial multiplier paired with a spatial vector observable. -/
def term (y : SI.System W) (i : Fin 4) (f : Space → ℝ) (X : Space → Space) :=
  Jet.product (frequency y i) (radialJet y i f) (Magnetic.moment y i X)

def pairJet (y : SI.System W) (i : Fin 4) (χ f g : Space → ℝ) (X Y : Space → Space) :=
  scalar i χ + term y i f X + term y i g Y

def Radial (f : Space → ℝ) :=
  ContDiff ℝ ∞ f ∧ ∀ p q : Space, ‖p‖ ^ 2 = ‖q‖ ^ 2 → f p = f q

theorem term_mem (y : SI.System W) (i : Fin 4)
    (h : Radial f) (c : ContDiff ℝ ∞ X) : term y i f X ∈ tests y i :=
  (Kinetic.closed y i).mul _ (radial_mem y i h.1 h.2) _ (moment_mem y i c)

theorem pair_mem (y : SI.System W) (i : Fin 4) (h : ContDiff ℝ ∞ χ)
    (a : Radial f) (b : Radial g) (l : ContDiff ℝ ∞ X) (m : ContDiff ℝ ∞ Y) :
    pairJet y i χ f g X Y ∈ tests y i :=
  (tests y i).add_mem ((tests y i).add_mem (scalar_mem y i h) (term_mem y i a l))
    (term_mem y i b m)

def vector (f g : Space → ℝ) (X Y : Space → Space) (z : Kinetic.State) :=
  f z.2.2 • X z.2.1 + g z.2.2 • Y z.2.1

theorem pair_read (y : SI.System W) (i : Fin 4) (χ f g : Space → ℝ)
    (X Y : Space → Space) (z : Kinetic.State) :
    (pairJet y i χ f g X Y).1 z = χ z.2.1 + ⟪z.2.2, vector f g X Y z⟫ := by
  simp [pairJet, term, scalar, radialJet, Magnetic.moment, Jet.product, vector, inner_add_right,
    real_inner_smul_right, add_assoc]

theorem pair_covariance (y : SI.System W) (i : Fin 4) (χ f g : Space → ℝ)
    (X Y : Space → Space) (z : Kinetic.State) :
    rateCov y i (pairJet y i χ f g X Y) (pairJet y i χ f g X Y) z =
      variance y i z (vector f g X Y z) := by
  rw [rateCov, variance, ← angular_square, damping, mul_assoc]
  simp [Jet.bracket, pairJet, term, scalar, Jet.product, radialJet, Magnetic.moment,
    vector, inner_add_right, real_inner_smul_right]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
