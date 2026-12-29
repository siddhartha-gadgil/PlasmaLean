/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSurface

/-! # The transverse and tangent limits of the displaced surface integral -/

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

theorem sample_limit {s : ℝ} (p : 0 < s) (v : Space) (q : Plane) :
    Tendsto (fun t => b.sample (a.g t) (t*s) v q) (𝓝[>] 0)
      (𝓝 (b.jac q * outward (b.n q) v)) := by
  simp only [sample,outward,mul_smul]
  rcases lt_trichotomy 0 ⟪b.n q,v⟫ with h|h|h
  · have k := (b.side q (s • v) (by rw [real_inner_smul_right]; exact mul_pos p h)).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [a.inside k] with t e
    rw [max_eq_left h.le,e,mul_one]
  · simp only [← h,max_self,zero_mul,mul_zero]
    exact tendsto_const_nhds
  have k := (b.side q (-(s • v)) (by
    rw [inner_neg_right,real_inner_smul_right]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg p h))).2
  rw [neg_neg] at k
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [a.outside k] with t e
  simp only [max_eq_right h.le,e,mul_zero]

theorem sample_measurable {g : Space → ℝ} (c : Continuous g) (u : ℝ) (v : Space) :
    AEStronglyMeasurable (b.sample g u v) cellMeasure :=
  b.ij.aestronglyMeasurable.mul (((b.cn.inner (𝕜:=ℝ) continuous_const).mul
    (c.comp (b.cf.add continuous_const))).aestronglyMeasurable)

theorem slice_limit {s : ℝ} (p : 0 < s) (v : Space) :
    Tendsto (fun t => ∫ q, b.sample (a.g t) (t*s) v q ∂cellMeasure)
      (𝓝[>] 0) (𝓝 (b.loss v)) := by
  exact tendsto_integral_filter_of_dominated_convergence (fun q => b.jac q * ‖v‖)
    (Prompt.short_time.mono fun t h => b.sample_measurable (a.smooth t h).continuous _ v)
    (Prompt.short_time.mono fun t h => ae_of_all _ (b.sample_bound (a.range t h) _ v))
    (b.ij.mul_const _) (ae_of_all _ (b.sample_limit a p v))

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
