/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimProfile

/-! # Directional error control near a blind polarization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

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
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Relaxation

theorem pair_error (r : Physical d L hi α K) (p : 0 ≤ η) (q : 0 < t) (s : ∀ i, 0 ≤ α i)
    (j : ‖(t^2)⁻¹ • regular r t - transition r (α 1*t) (α 4*t)‖ ≤ η)
    {B : ℝ} (y : ‖transition r (α 1*t) (α 4*t)‖ ≤ B)
    (n : ‖e‖ = 1) (h : Precise d D η C) (k : (1+α 0+α 2)*t ≤ C) :
    let P := Sensor.probe D e
    ‖P (signature r t) - P (wavePair r t)‖ ≤
      2*η*(1+2*B+‖P (wavePair r t)‖) := by
  intro P
  let U := prediction r (α 0) (α 2) (α 1*t) (α 4*t)
  let V := transition r (α 1*t) (α 4*t)
  let T := Relaxation.tangent d.profile.data (α 0) (α 2)
  let W := Relaxation.secant d.profile.data (α 0) (α 2) t
  have a := h.active p q s k e
  have b := P.le_of_opNorm_le (probe_cap D n) ((t^2)⁻¹ • regular r t - V)
  rw [one_mul] at b
  have m := b.trans j
  rw [driven r q] at m
  have v : ‖P (divided r t - U)‖ ≤ η + η*(2*‖P T‖) := by
    have z : divided r t - U = divided r t - W - V + (W - T) := by
      change divided r t - (T+V) = _
      abel
    rw [z,map_add]
    exact (norm_add_le ..).trans (add_le_add m a)
  have z : ‖P T‖ ≤ B + ‖P U‖ := by
    rw [show T = U-V from (add_sub_cancel_right T V).symm,map_sub]
    apply (norm_sub_le ..).trans
    rw [add_comm]
    exact add_le_add_left ((P.le_of_opNorm_le (probe_cap D n) V).trans (by rw [one_mul]; exact y)) _
  rw [show P (signature r t) = P (normalizedChange r t) from probe_project D e _,
    show normalizedChange r t = (-2:ℝ) • divided r t from rfl,
    show wavePair r t = (-2:ℝ) • U from rfl,map_smul,map_smul,← smul_sub,
    ← map_sub,norm_smul,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
  linarith only [v,mul_le_mul_of_nonneg_left z p]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
