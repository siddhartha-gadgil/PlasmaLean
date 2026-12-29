/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxTranslation

/-! # First variation of the translated launch probe -/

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

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

namespace Surface

variable (b : Surface D) (a : Probes D)

theorem sweep {g : Space → ℝ} (c : ContDiff ℝ 1 g) (k : HasCompactSupport g)
    (r : ∀ x, g x ∈ Icc (0:ℝ) 1) (v : Space) (p : 0 < t) :
    ((∫ x in D, g x) - (∫ x in D, g (x + t • v))) / t = b.average g t v := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => b.derivative c k v u) ((b.slice_cont c.continuous r v).neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at e
  simp only [volumeAt,zero_smul,add_zero] at e
  rw [average,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left
      (fun a => ∫ q, b.sample g a v q ∂cellMeasure) p.ne',mul_zero,mul_one,
    smul_eq_mul,← div_eq_inv_mul]
  exact congrArg (· / t) (by linarith only [e])

theorem translation (v : Space) :
    Tendsto (fun t => ((∫ x in D, a.g t x) - (∫ x in D, a.g t (x+t • v))) / t)
      (𝓝[>] 0) (𝓝 (b.loss v)) := by
  refine (b.average_limit a v).congr' ?_
  filter_upwards [Prompt.short_time] with t h
  exact (b.sweep ((a.smooth _ h).of_le (by simp)) (a.compact _ h) (a.range _ h) v h.1).symm

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
