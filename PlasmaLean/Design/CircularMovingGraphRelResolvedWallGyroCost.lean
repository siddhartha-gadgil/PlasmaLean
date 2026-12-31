/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallGyroJet

/-! # Angular noise cost on a magnetic shell -/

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

theorem variance_upper {w : Space} (g : 0 ≤ damping y i z) :
    variance y i z w ≤ damping y i z * (‖z.2.2‖ ^ 2 * ‖w‖ ^ 2) :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) g

theorem variance_response (g : 0 ≤ damping y i z)
    (k : 0 < d ^ 2 + ‖b‖ ^ 2) (e : ⟪b, n⟫ = 0) :
    variance y i z (response d b n) ≤
      damping y i z * (‖z.2.2‖ ^ 2 * ‖n‖ ^ 2) / (d ^ 2 + ‖b‖ ^ 2) := by
  refine (variance_upper g).trans_eq ?_
  rw [response_normal k e]
  ring

/-- The angular frequency in radians per second at this momentum. -/
def omega (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :=
  pace i z.2.2 * ‖field y i z‖

theorem scale_rates (y : SI.System W) (i : Fin 4) (z : Kinetic.State) :
    damping y i z ^ 2 + omega y i z ^ 2 =
      pace i z.2.2 ^ 2 * (drag y i z ^ 2 + ‖field y i z‖ ^ 2) := by
  have p := pace_pos i z.2.2
  rw [omega, drag]
  field_simp

def reachSq (y : SI.System W) (i : Fin 4) (z : Kinetic.State) (n : Space) :=
  ‖SI.speed i z.2.2‖ ^ 2 * ‖n‖ ^ 2 / (damping y i z ^ 2 + omega y i z ^ 2)

theorem strength (k : 0 < drag y i z ^ 2 + ‖field y i z‖ ^ 2)
    (e : ⟪field y i z, n⟫ = 0) :
    ‖z.2.2‖ ^ 2 * ‖response (drag y i z) (field y i z) n‖ ^ 2 = reachSq y i z n := by
  have p := pace_pos i z.2.2
  rw [response_normal k e, reachSq, scale_rates, speed_norm]
  change _ = (pace i z.2.2 * ‖z.2.2‖) ^ 2 * _ / _
  field_simp

theorem local_price (g : 0 ≤ damping y i z)
    (k : 0 < drag y i z ^ 2 + ‖field y i z‖ ^ 2) (e : ⟪field y i z, n⟫ = 0) :
    variance y i z (response (drag y i z) (field y i z) n) ≤
      damping y i z * reachSq y i z n :=
  (variance_upper g).trans_eq (congrArg (damping y i z * ·) (strength k e))

end WallDiffusion.Gyro
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
