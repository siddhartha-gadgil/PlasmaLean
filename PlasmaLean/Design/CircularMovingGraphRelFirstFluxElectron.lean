/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSpeed

/-! # Lower speed of the actual sharp electron launch population -/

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

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem sharp_support (j : a.Sharp) :
    ∀ᵐ x ∂z.electronFlow 0, shellK (restEnergy Bosch.electron) x ≤ 34 := by
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  rw [z.electronFlow_eq k]
  apply (ae_withDensity_iff (z.control.profile k).window.smooth.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards with x h
  by_contra! v
  apply h
  change ENNReal.ofReal (mix (z.control.u 0) (a.p.low.density x) (a.p.high.density x)) = 0
  rw [j.1.cutoff x (by linarith only [v]),j.2.cutoff x v.le]
  simp [mix]

theorem initial_pressure :
    z.control.u 0 ∈ Ico 25.5 25.51 := by
  rw [Control.u,Control.ash,z.control.s.zl,z.control.s.zw,z.control.s.zb,z.control.s.zf]
  constructor <;> linarith only [z.control.fuel.1,z.control.fuel.2]

theorem electrons (j : a.Sharp) :
    0.268 < number (z.electronFlow 0) (restEnergy Bosch.electron) := by
  apply electron_lower _ mass_bounds.1 (by linarith only [mass_bounds.2.1])
    (initial_pressure z).1 (sharp_support z j)
  have k : (0:ℝ) ∈ Icc 0 10 := by norm_num
  rw [z.electronFlow_eq k,← (z.control.values k).1]
  exact (z.profile_laws k).2

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
