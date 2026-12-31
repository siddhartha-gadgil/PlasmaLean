/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetSum

/-! # Comparing polarized measurements with the exact quadratic coefficient -/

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

def divided (r : Physical d L hi α K) (t : ℝ) :=
  (t^2)⁻¹ • (actual r t - field v d.width d.length)

theorem driven (r : Physical d L hi α K) (y : 0 < t) :
    (t^2)⁻¹ • regular r t =
      divided r t - Relaxation.secant d.profile.data (α 0) (α 2) t := by
  rw [regular,transient,smul_sub,smul_smul,show (t^2)⁻¹*t = t⁻¹ by field_simp,
    Relaxation.secant,mul_comm (α 0),mul_comm (α 2)]
  rfl

theorem tangent_jet (r : Physical d L hi α K) (s t : ℝ) :
    Relaxation.tangent d.profile.data s t = jet r s t - jet r 0 0 := by
  rw [jet_zero,jet,coefficient,smul_add,add_sub_cancel_right,
    Relaxation.tangent,Relaxation.slope,Relaxation.slope,smul_add]
  simp only [inv_neg,neg_smul,smul_neg,smul_comm (2:ℝ)⁻¹]

theorem probe_jet (r : Physical d L hi α K) (s t : ℝ) :
    2 * ‖Sensor.probe D e (jet r s t)‖ =
      ‖Sensor.probe D e (coefficient r s t)‖ := by
  rw [jet,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,abs_of_pos
    (by norm_num : 0 < (2:ℝ))]
  ring

theorem comparison (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K)
    (p : 0 ≤ η) (q : 0 < t) (s : ∀ i, 0 ≤ α i)
    (j : ‖(t^2)⁻¹ • regular r t - jet r₀ 0 0‖ ≤ η)
    (n : ‖e‖ = 1) (h : Precise d D η C) (k : Angular.six α*t ≤ C) :
    let P := Sensor.probe D e
    let U := coefficient r₀ (α 0) (α 2)
    |‖P (signature r t)‖ - ‖P U‖| ≤ 2*η*(1+‖baseline r₀‖+‖P U‖) := by
  intro P U
  let T := Relaxation.tangent d.profile.data (α 0) (α 2)
  let W := Relaxation.secant d.profile.data (α 0) (α 2) t
  have a := h.angular p q s k e
  have b := P.le_of_opNorm_le (probe_cap D n)
    ((t^2)⁻¹ • regular r t - jet r₀ 0 0)
  rw [one_mul] at b
  have m := b.trans j
  rw [driven r q] at m
  have v : ‖P (divided r t - jet r₀ (α 0) (α 2))‖ ≤ η + η*(2*‖P T‖) := by
    have z : divided r t - jet r₀ (α 0) (α 2) =
        divided r t - W - jet r₀ 0 0 + (W - T) := by
      unfold T
      rw [tangent_jet r₀]
      abel
    rw [z,map_add]
    exact (norm_add_le ..).trans (add_le_add m a)
  have z : 2*‖P T‖ ≤ ‖baseline r₀‖ + ‖P U‖ := by
    rw [show T = _ from tangent_jet r₀ (α 0) (α 2),map_sub]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_add,probe_jet,probe_jet,add_comm]
    simp only [coefficient,zero_smul,zero_add,U]
    exact add_le_add_left ((P.le_of_opNorm_le (probe_cap D n) _).trans (by rw [one_mul])) _
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [show P (signature r t) = P (normalizedChange r t) from probe_project D e _,
    show normalizedChange r t = (-2:ℝ) • divided r t from rfl]
  nth_rw 1 [show P U = (-2:ℝ) • P (jet r₀ (α 0) (α 2)) from by
      rw [← map_smul,jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)] ]
  rw [map_smul,← smul_sub,← map_sub,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (v.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left z p) _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
