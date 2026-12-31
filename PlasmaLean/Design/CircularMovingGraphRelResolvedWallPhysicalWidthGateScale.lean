/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalWidthCooling
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdTemper

/-! # Density control at the activation threshold -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion Fast Fast.Charged

namespace Width
variable {r s t δ l A C : ℝ}

variable {θ P H : ℝ} {D : Space →ₗ[ℝ] Space}

private theorem middle (e : θ ∈ Icc (3 / 8 : ℝ) (1 / 2)) :
    θ / (tempered θ)^2 ≤ 0.6 := by
  let z := 1 - Matched.switch θ * Real.log θ / 30
  obtain ⟨lo,hi⟩ := e
  have t : θ ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have a : 0 < θ := by linarith
  have h : 0 < z := zero_lt_one.trans_le (temper_range t).1
  have p : Matched.switch θ ≤ 1 / 2 := by
    have k := Real.smoothTransition.monotone (show (1 : ℝ) / 2 ≤ 4*θ-1 by linarith)
    rw [Real.smoothTransition.half] at k
    unfold Matched.switch
    linarith
  have j : θ * z^60 ≤ 1 := by
    apply (Real.log_nonpos_iff (by positivity : 0 ≤ θ * z^60)).mp
    rw [Real.log_mul a.ne' (pow_pos h 60).ne',Real.log_pow]
    push_cast
    have v := mul_le_mul_of_nonpos_right p (Real.log_nonpos t.1 t.2)
    have m := Real.log_le_sub_one_of_pos h
    unfold z at *
    linarith only [v,m]
  rw [show tempered θ = z⁻¹ ^ 6 from rfl]
  apply le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (by norm_num)
  calc
    _ = θ^4 * (θ * z^60) := by rw [← pow_mul,inv_pow,div_inv_eq_mul]; ring
    _ ≤ (1 / 2 : ℝ)^4 := (mul_le_of_le_one_right (by positivity) j).trans
      (pow_le_pow_left₀ t.1 hi _)
    _ ≤ _ := by norm_num

theorem temper_gate (t : θ ∈ Icc (0 : ℝ) 1) (p : θ ≤ 0.6) :
    θ / (tempered θ)^2 ≤ 0.6 := by
  rcases le_total θ (3/8) with a|a
  · linarith only [a,(cooling_increase t.1 (temper_bounds t) (temper_cap t)).1]
  rcases le_total θ (1 / 2) with b|b
  · exact middle ⟨a,b⟩
  have h : tempered θ = 1 := by
    simp [tempered,Matched.switch,Real.smoothTransition.one_of_one_le
      (show 1 ≤ 4*θ-1 by linarith)]
  simpa only [h,one_pow,div_one] using p

theorem corrected_bounds (x : Zone v.a c 1) (h : l ∈ Ioc (0 : ℝ) 1)
    (p : 0 ≤ P) (e : η ≤ 1 / 128)
    (u : ∀ a, |⟪D a, a⟫| ≤ η * P * ‖a‖ ^ 2) :
    (127 / 128 * P) / (32 * l) ≤ (calibrated x).number l P D ∧
    (calibrated x).number l P D ≤ (129 / 128 * P) / (32 * l ^ 2) := by
  have a := (abs_le.mp (trace_bound u)).1
  have b := (abs_le.mp (trace_bound u)).2
  have k := mul_le_mul_of_nonneg_right e p
  have t := number_squeeze x h (D:=D) (P:=P) (by linarith)
  have l₀ := h.1
  constructor
  · exact (div_le_div_of_nonneg_right (by linarith only [a,k]) (by positivity)).trans t.1
  exact t.2.trans (div_le_div_of_nonneg_right (by linarith only [b,k]) (by positivity))

theorem number_bound (x : Zone v.a c 1) (h : l ∈ Ioc (0 : ℝ) 1)
    (p : 0 ≤ P) (e : η ≤ 1 / 128)
    (u : ∀ a, |⟪D a, a⟫| ≤ η * P * ‖a‖ ^ 2)
    (m : 0 ≤ H) (j : P ≤ H * θ) (g : θ / l ^ 2 ≤ C) :
    (calibrated x).number l P D ≤ 129 * H / 4096 * C := by
  refine (corrected_bounds x h p e u).2.trans ?_
  calc
    _ ≤ (129 / 128 * (H * θ)) / (32 * l ^ 2) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left j (by norm_num)) (by positivity)
    _ = 129 * H / 4096 * (θ / l ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
