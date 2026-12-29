/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxScaledTransfer

/-! # Launch jumps for the two protected density levels -/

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


variable {I O : Set Space} {u : Capped W} {μ : Measure Space}

def Abundance (I O : Set Space) (u : Capped W) (μ : Measure Space) :=
  ∀ w : Space → ℝ, ContDiff ℝ ∞ w → ∀ᵐ x ∂volume,
    SI.System.Split I O
      (u.moment w 0 x = 10^20*1*(∫ p, w p ∂μ))
      (u.moment w 0 x = 10^20*0.9*(∫ p, w p ∂μ))
      (u.moment w 0 x = 0) x

theorem Abundance.first (a : Abundance I O u μ) (j : IsOpen O) :
    JumpLaw I ∅ O u (ENNReal.ofReal (10^20*0.1) • μ) := by
  intro w c
  refine ⟨10^20*0.9*(∫ p, w p ∂μ),?_⟩
  filter_upwards [ae_restrict_of_ae (a w c),ae_restrict_mem j.measurableSet] with x h r
  intro _
  by_cases m : x ∈ I
  · rw [h.first m,indicator_of_mem m,integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
    ring
  rw [h.second r m,indicator_of_notMem m,add_zero]

theorem Abundance.second (a : Abundance I O u μ) :
    JumpLaw O I W u (ENNReal.ofReal (10^20*0.9) • μ) := by
  intro w c
  refine ⟨0,?_⟩
  filter_upwards [ae_restrict_of_ae (a w c)] with x h
  intro r
  by_cases m : x ∈ O
  · rw [h.second m r,indicator_of_mem m,integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,zero_add]
  rw [h.outside m,indicator_of_notMem m,add_zero]

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
