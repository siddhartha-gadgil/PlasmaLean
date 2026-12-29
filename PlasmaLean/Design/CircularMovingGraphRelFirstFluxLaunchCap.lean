/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxRightDerivative
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxReadings

/-! # Bounded support and rescaling of the six launch moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)


theorem launch_cap (i : Fin 6) :
    ∀ᵐ p ∂initialLaw z i, p ∈ closedBall (0:Space) (200 + masses i) := by
  filter_upwards [(launch z i).cut] with p hp
  have m := masses_pos i
  have k := shellK_nonneg (masses i) p
  rw [mem_closedBall_zero_iff]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 200 + masses i)).mp
  rw [shell_id (m:=masses i)]
  apply le_trans (mul_le_mul hp (add_le_add le_rfl hp)
    (by positivity : 0 ≤ 2*masses i + shellK (masses i) p) (by norm_num))
  nlinarith only [sq_nonneg (masses i)]

theorem Surface.positive_scale (b : Surface D) {k : ℝ} (h : 0 ≤ k) (v : Space) :
    b.loss (k • v) = k * b.loss v := by
  rw [loss,loss,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [outward,outward,real_inner_smul_right,mul_left_comm k,mul_max_of_nonneg _ _ h,mul_zero]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
