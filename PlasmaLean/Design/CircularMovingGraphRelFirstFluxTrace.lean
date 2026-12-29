/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxPartition

/-! # Recovering outward transfer by a common sequence of weak flux tests -/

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


def measured (g : Space → ℝ) (J : ℝ → Space → Space) (T : ℝ) :=
  -(∫ u in (0:ℝ)..T, testFlux g J u)

theorem Probes.trace (a : Probes D) (p : Balance W H M ρ S J)
    (sub : D ⊆ W) (r : T ∈ Icc 0 H) :
    Tendsto (fun t => measured (a.g t) J T) (𝓝[>] 0) (𝓝 (exported D ρ S T)) := by
  let E := fun t : ℝ => (2 + |T-0|) * (M * (a.C*t^2))
  have i : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous E := by unfold E; fun_prop
    have d : E 0 = 0 := by unfold E; ring
    have s : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) := c.continuousWithinAt
    rw [d] at s
    exact s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ i
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
  have y := p.approx a.regular sub (a.smooth t h) (a.compact t h) (a.sub t h) (a.range t h)
    ⟨le_rfl,p.duration⟩ r
  have k : exported D ρ S 0 = 0 := by simp [exported]
  rw [k,sub_zero] at y
  rw [Real.norm_eq_abs,abs_sub_comm,measured,sub_neg_eq_add]
  exact y.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a.error t h) p.pos)
    (by positivity))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
