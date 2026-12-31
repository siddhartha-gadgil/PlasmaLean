/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroPlane

/-! # The full kinetic drift of a corrected height at finite collision rate -/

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

def pace (i : Fin 4) (p : Space) := SI.light * (H (SI.rest i) p)⁻¹

def damping (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :=
  2 * frequency y i z

/-- A spatial vector in inverse length units. -/
def field (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :=
  Collar.coupling i • y.B z.1 z.2.1

def drag (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :=
  damping y i z / pace i z.2.2

theorem pace_pos (i : Fin 4) (p : Space) : 0 < pace i p :=
  mul_pos light_pos (inv_pos.mpr (H_pos (SI.rest_pos i) p))

theorem velocity (i : Fin 4) (p : Space) : SI.speed i p = pace i p • p :=
  smul_smul _ _ _

theorem shift_force (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (w : Space) :
    ⟪angularDrift y i z, w⟫ = Collar.coupling i * ⟪y.E z.1 z.2.1, w⟫ +
      ⟪SI.speed i z.2.2, cross (field y i z) w - drag y i z • w⟫ := by
  have h : cross (field y i z) w = Collar.coupling i • cross (y.B z.1 z.2.1) w := by
    simp only [field, ← crossBilinear_apply, map_smul]
    rfl
  simp only [angularDrift, lorentz, SI.force, h, inner_sub_left, inner_add_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, cycle, velocity, drag, damping, Collar.coupling]
  have t := pace_pos i z.2.2
  field_simp
  ring

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
