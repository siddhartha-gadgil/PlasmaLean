/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxAverageField
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteMaxwellGauss

/-! # A smooth electric flux trace with no pointwise field on the pressure surface -/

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


variable {t ε : ℝ}

theorem Probes.mass_limit (a : Probes D) (sub : D ⊆ W) (m : Measurable (ρ t))
    (h : ∀ᵐ x ∂volume.restrict W, ‖ρ t x‖ ≤ M) :
    Tendsto (fun r => testMass (a.g r) ρ t) (𝓝[>] 0) (𝓝 (Cuts.mass D ρ t)) := by
  let E := fun r : ℝ => |M| * (a.C*r^2)
  have y : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) :=
    (by unfold E; fun_prop : Continuous E).continuousWithinAt
  have i : E 0 = 0 := by simp [E]
  rw [i] at y
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ y
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  rw [norm_sub_rev]
  exact a.probe_error hr sub (abs_nonneg M) m (h.mono fun _ i => i.trans (le_abs_self _))

theorem Probes.gauss (a : Probes D) (sub : D ⊆ W) (g : Cuts.Gauss W H ε ρ J)
    (ht : t ∈ Icc 0 H) :
    Tendsto (fun r => -testFlux (a.g r) J t) (𝓝[>] 0) (𝓝 (Cuts.mass D ρ t/ε)) := by
  obtain ⟨m,M,h⟩ := g.density t ht
  refine ((a.mass_limit sub m h).div_const ε).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r h
  exact (g.law _ ht _ (a.smooth _ h) (a.compact _ h) ((a.sub _ h).trans sub)).symm

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
