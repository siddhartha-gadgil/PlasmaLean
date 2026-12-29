/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxSweep

/-! # Uniform control of the geometric response to a velocity change -/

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

theorem loss_change (v u : Space) : ‖b.loss v - b.loss u‖ ≤ b.area * ‖v-u‖ := by
  rw [loss,loss,← integral_sub (b.loss_int v) (b.loss_int u),area,← integral_mul_const]
  apply norm_integral_le_of_norm_le (b.ij.mul_const _)
  filter_upwards with q
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (b.positive q).le]
  apply mul_le_mul_of_nonneg_left _ (b.positive q).le
  have j : |⟪b.n q,v⟫ - ⟪b.n q,u⟫| ≤ ‖v-u‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.unit,one_mul])
  rw [Real.norm_eq_abs,outward,outward]
  rw [abs_le] at j ⊢
  rw [max_def,max_def]
  split <;> split <;> constructor <;> linarith [norm_nonneg (v-u)]

theorem loss_cont : Continuous b.loss := by
  apply (LipschitzWith.of_dist_le_mul (K:=⟨b.area,b.area_pos.le⟩) _).continuous
  intro v u
  rw [dist_eq_norm,dist_eq_norm]
  exact b.loss_change v u

theorem loss_bound (v : Space) : ‖b.loss v‖ ≤ b.area * ‖v‖ := by
  have h : b.loss 0 = 0 := by simp [loss,outward]
  simpa only [h,sub_zero] using b.loss_change v 0

theorem average_bound {g : Space → ℝ} (r : ∀ x, g x ∈ Icc (0:ℝ) 1) (v : Space) (t : ℝ) :
    ‖b.average g t v‖ ≤ b.area * ‖v‖ := by
  have h (s : ℝ) : ‖∫ q, b.sample g (t*s) v q ∂cellMeasure‖ ≤ b.area * ‖v‖ := by
    rw [area,← integral_mul_const]
    exact norm_integral_le_of_norm_le (b.ij.mul_const _)
      (ae_of_all _ (b.sample_bound r _ v))
  simpa [average] using
    norm_integral_le_of_norm_le
      (integrableOn_const (μ:=volume) (s:=Ioc (0:ℝ) 1)
        (C:=b.area * ‖v‖) measure_Ioc_lt_top.ne) (ae_of_all _ h)

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
