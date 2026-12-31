/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeStorePaid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthGateExterior
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthMargins

/-! # Retaining the density in the two-zone yield bound -/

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



open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {a : Preparation} {N : ℝ}

/-- Keeping the common scale in both the hazard and the initial event
rate permits different quantitative margins in the two zones. -/
theorem hazard_scaled (z : Zone a c N) :
    effective (Kernel.law a.ht) (Kernel.law a.ht) (0.01*N) (Kernel.kernel c a.θ)
      z.u z.v 0 ≤ 0.042205*N := by
  have m := (Kernel.cut z.fit a.ht).1.1
  rw [initial_squares z.d,div_le_iff₀ ((by norm_num : (0:ℝ) < 2.549).trans m)]
  have n : 0 ≤ N := by linarith only [z.density.1]
  linarith only [mul_le_mul_of_nonneg_left (major_squares z.fit a.ht) n,
    mul_le_mul_of_nonneg_left m.le n,n]

theorem event_floor (z : Zone a c N) (p : t ∈ Icc (0:ℝ) 10) :
    (0.01*N*2.549/4) * Real.exp (-(0.042205*N)*t) ≤
      eventRate (Kernel.law a.ht) (Kernel.law a.ht) (0.01*N) (Kernel.kernel c a.θ) z.u z.v t := by
  have n : 0 ≤ N := by linarith only [z.density.1]
  have h := rate_support z.d (left_mem_Icc.mpr z.d.duration.1) p
  rw [sub_zero] at h
  rw [mul_comm]
  refine le_trans (mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (by positivity) (Real.exp_pos _).le) h
  · linarith only [mul_le_mul_of_nonneg_right (hazard_scaled z) p.1]
  simp only [eventRate,z.d.init₁,z.d.init₂,mul_one]
  linarith only [mul_le_mul_of_nonneg_left (Kernel.cut z.fit a.ht).1.1.le n]

def gainFloor (N : ℝ) :=
  17589/50 * (0.01*2.549/4)/0.042205 * (1 - Real.exp (-0.42205*N))

theorem launch_floor (z : Zone a c N) :
    gainFloor N ≤ 17589 * z.s.burn 10 / 50 := by
  let B := fun s : ℝ => (0.01*2.549/4)/0.042205 * (1-Real.exp (-(0.042205*N)*s))
  have db (s : ℝ) : HasDerivAt B ((0.01*N*2.549/4) * Real.exp (-(0.042205*N)*s)) s := by
    convert ((((hasDerivAt_id' s).const_mul (-(0.042205*N))).exp.const_sub 1).const_mul
      ((0.01*2.549/4)/0.042205)) using 1
    ring
  have ie : IntervalIntegrable (fun s => (0.01*N*2.549/4) * Real.exp (-(0.042205*N)*s))
      volume 0 10 := Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_mono_on z.d.duration.1 ie
    (z.d.continuous_eventRate.intervalIntegrable_of_Icc z.d.duration.1)
    (fun _ => event_floor z)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => db s) ie,
    show B 0 = 0 by simp [B],sub_zero] at h
  have k : B 10 ≤ z.s.burn 10 := by rw [z.s.events (by norm_num)]; exact h
  unfold B at k
  rw [show -(0.042205*N)*10 = -0.42205*N by ring] at k
  rw [gainFloor]
  linarith only [k]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
