/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroLocal

/-! # The corrected stochastic height and its exact angular variation -/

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

def heightJet (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (F : Space → Space) :
    Jet Kinetic.State :=
  scalar i χ + Magnetic.moment y i F

theorem height_mem (y : SI.System W) (i : Fin 4) (h : ContDiff ℝ ∞ χ)
    (f : ContDiff ℝ ∞ F) : heightJet y i χ F ∈ tests y i :=
  (tests y i).add_mem (scalar_mem y i h) (moment_mem y i f)

/-- The part unaccounted for by gyro-motion and angular damping. -/
def residual (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (n w : Space) :=
  n + cross (field y i z) w - drag y i z • w

theorem drift (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (F : Space → Space)
    (z : Kinetic.State) :
    (heightJet y i χ F).2.1 z =
      ⟪SI.speed i z.2.2, residual y i z (_root_.gradient χ z.2.1) (F z.2.1)⟫ +
      Collar.coupling i * ⟪y.E z.1 z.2.1, F z.2.1⟫ +
      ⟪z.2.2, fderiv ℝ F z.2.1 (SI.speed i z.2.2)⟫ := by
  simp only [heightJet, scalar, Magnetic.moment, Prod.snd_add, Prod.fst_add, Pi.add_apply, residual,
    shift_force, inner_add_right, inner_sub_right]
  rw [real_inner_comm (_root_.gradient _ _) _, inner_gradient_left]
  ring

def variance (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (w : Space) :=
  damping y i z * (‖z.2.2‖ ^ 2 * ‖w‖ ^ 2 - ⟪z.2.2, w⟫ ^ 2)

theorem rate (y : SI.System W) (i : Fin 4) (χ : Space → ℝ) (F : Space → Space)
    (z : Kinetic.State) :
    rateCov y i (heightJet y i χ F) (heightJet y i χ F) z = variance y i z (F z.2.1) := by
  rw [rateCov, variance, ← angular_square, damping, mul_assoc]
  simp [Jet.bracket, heightJet, scalar, Magnetic.moment]

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
