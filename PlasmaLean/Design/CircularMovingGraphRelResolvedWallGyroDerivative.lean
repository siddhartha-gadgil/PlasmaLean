/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroPair

/-! # The full kinetic drift with a momentum-dependent correction -/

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

def spatial (i : Fin 4) (f g : Space → ℝ) (X Y : Space → Space) (z : Kinetic.State) :=
  f z.2.2 • fderiv ℝ X z.2.1 (SI.speed i z.2.2) +
  g z.2.2 • fderiv ℝ Y z.2.1 (SI.speed i z.2.2)

def momentum (y : SI.System W) (i : Fin 4) (f g : Space → ℝ)
    (X Y : Space → Space) (z : Kinetic.State) :=
  fderiv ℝ f z.2.2 (lorentz y i z) • X z.2.1 +
  fderiv ℝ g z.2.2 (lorentz y i z) • Y z.2.1

def remainder (y : SI.System W) (i : Fin 4) (χ f g : Space → ℝ)
    (X Y : Space → Space) (z : Kinetic.State) :=
  ⟪SI.speed i z.2.2, residual y i z (_root_.gradient χ z.2.1) (vector f g X Y z)⟫ +
  Collar.coupling i * ⟪y.E z.1 z.2.1, vector f g X Y z⟫ +
  ⟪z.2.2, spatial i f g X Y z⟫ + ⟪z.2.2, momentum y i f g X Y z⟫

theorem term_value (y : SI.System W) (i : Fin 4) (f : Space → ℝ)
    (X : Space → Space) (z : Kinetic.State) :
    (term y i f X).2.1 z =
      f z.2.2 * (⟪angularDrift y i z, X z.2.1⟫ +
        ⟪z.2.2, fderiv ℝ X z.2.1 (SI.speed i z.2.2)⟫) +
      fderiv ℝ f z.2.2 (lorentz y i z) * ⟪z.2.2, X z.2.1⟫ := by
  simp [term, Jet.product, Jet.bracket, radialJet, Magnetic.moment, mul_comm]

theorem pair_drift (y : SI.System W) (i : Fin 4) (χ f g : Space → ℝ)
    (X Y : Space → Space) (z : Kinetic.State) :
    (pairJet y i χ f g X Y).2.1 z = remainder y i χ f g X Y z := by
  have a : (pairJet y i χ f g X Y).2.1 z =
      fderiv ℝ χ z.2.1 (SI.speed i z.2.2) +
      ⟪angularDrift y i z, vector f g X Y z⟫ +
      ⟪z.2.2, spatial i f g X Y z⟫ + ⟪z.2.2, momentum y i f g X Y z⟫ := by
    simp only [pairJet, scalar, Prod.snd_add, Prod.fst_add, Pi.add_apply, term_value,
      vector, spatial, momentum, inner_add_right, real_inner_smul_right]
    ring
  rw [a, shift_force, remainder, residual, inner_sub_right, inner_sub_right,
    inner_add_right, real_inner_comm (_root_.gradient _ _) _, inner_gradient_left]
  ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
