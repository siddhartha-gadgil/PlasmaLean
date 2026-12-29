/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxAbundance

/-! # The capped SI moment equals the launch cell moment for every smooth test -/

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

variable {u : Capped W} {i : Fin 6} {x : Space} {d : Mild.Cell}

theorem launch_moment (h : Spatial.Matches u.R i (fun z => 10^20 * d z) (u.f 0 x))
    (w : Space → ℝ) : u.moment w 0 x = 10^20 * (∫ p : Space, d (i,p) * w p) := by
  rw [Cuts.Capped.moment,PhaseMoment.mean,PhaseMoment.cap,← integral_indicator measurableSet_ball,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [← mul_assoc,hp]
  by_cases a : p ∈ ball (0:Space) u.R
  · rw [indicator_of_mem a,indicator_of_mem a,Cuts.part,mul_comm]
  rw [indicator_of_notMem a,indicator_of_notMem a,zero_mul]

theorem launch_vacuum (h : Spatial.Matches u.R i (fun z => 10^20 * d z) (u.f 0 x))
    (a : d = 0) (w : Space → ℝ) : u.moment w 0 x = 0 := by
  rw [launch_moment h,a]
  have y : (∫ p : Space, (0 : Mild.Cell) (i,p) * w p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [species_ae (Lp.coeFn_zero ℝ 1 Species.μ) i] with p hp
    rw [hp]
    exact zero_mul _
  rw [y,mul_zero]

theorem launch_inventory (h : Spatial.Matches u.R i (fun z => 10^20 * d z) (u.f 0 x))
    {a : Preparation} {c N : ℝ} (z : Zone a c N)
    (j : d = (inventory z).cell 0) {w : Space → ℝ} (m : Measurable w) :
    u.moment w 0 x = 10^20*N*(∫ p, w p ∂initialLaw z i) := by
  have y : Column.Measurements z ((inventory z).cell 0) 0 :=
    (inventory z).test (by norm_num : (0:ℝ) ∈ Icc 0 10)
  rw [launch_moment h,j,y i w m,species_zero,mul_assoc]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
