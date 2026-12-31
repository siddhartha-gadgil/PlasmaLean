/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioGain

/-! # Separate numerical floors and guaranteed yield of the unmodified stock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}



open Width

/-- Ten-second gain of the untouched nominal zone. -/
theorem inner_gain : 18.287 < gainFloor 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.42205) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have m := mul_le_mul_of_nonneg_left h (Real.exp_pos (-0.42205)).le
  rw [← Real.exp_add,show (-0.42205:ℝ)+8441/20000=0 by norm_num,Real.exp_zero] at m
  rw [gainFloor,mul_one]
  linarith only [m]

/-- The 0.9-density zone pays a smaller per-particle yield. -/
theorem ring_gain : 16.786 < gainFloor 0.9 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.379845) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have m := mul_le_mul_of_nonneg_left h (Real.exp_pos (-0.379845)).le
  rw [← Real.exp_add,show (-0.379845:ℝ)+75969/200000=0 by norm_num,Real.exp_zero] at m
  rw [gainFloor,show (-0.42205:ℝ)*0.9 = -0.379845 by norm_num]
  linarith only [m]

/-- A geometric lower bound retaining the larger yield of the core. -/
def worth (v : Device τ β) (W : Set Space) :=
  18.287 * volume.real (innerCell v W) + 16.786 * (0.9 * volume.real (ringCell v W))

theorem guaranteed_yield (x : Zone v.a c 1) (y : Zone v.a c 0.9) (W : Set Space) :
    50 * worth v W ≤ 17589 * regularYield x y W := by
  have i := inner_gain.le.trans (launch_floor x)
  have j := ring_gain.le.trans (launch_floor y)
  rw [worth,regularYield]
  linarith only [mul_le_mul_of_nonneg_right i (measureReal_nonneg (s:=innerCell v W)
    (μ:=volume)),mul_le_mul_of_nonneg_right j (measureReal_nonneg (s:=ringCell v W) (μ:=volume))]

theorem worth_eq (v : Device τ β) (W : Set Space) :
    worth v W = 16.786 * regularStock v W + 1.501 * volume.real (innerCell v W) := by
  rw [worth, regularStock]
  ring

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
