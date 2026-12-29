/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointAlpha

/-! # Momentum dilation of measured balls and phase tests -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


theorem cap_scale (p : 0 < a) (R : ℝ) :
    (PhaseMoment.cap R).map (fun v : Space => a • v) =
      ENNReal.ofReal ((a^3)⁻¹) • PhaseMoment.cap (a * R) := by
  have b : (fun v : Space => a • v) ⁻¹' ball 0 (a * R) = ball 0 R := by
    ext x
    simp [norm_smul,Real.norm_of_nonneg p.le,mul_lt_mul_iff_right₀ p]
  have m := Measure.map_addHaar_smul (volume : Measure Space) p.ne'
  rw [show Module.finrank ℝ Space = 3 from by simp [Space],abs_of_pos (by positivity)] at m
  unfold PhaseMoment.cap
  rw [← b,← Measure.restrict_map (by fun_prop) measurableSet_ball,m,Measure.restrict_smul]

theorem product_scale {X : Type} [MeasurableSpace X] (μ : Measure X) (p : 0 < a) (R : ℝ) :
    (μ.prod (PhaseMoment.cap R)).map (Prod.map id (fun v : Space => a • v)) =
      ENNReal.ofReal ((a^3)⁻¹) • μ.prod (PhaseMoment.cap (a * R)) := by
  rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,cap_scale p,
    Measure.prod_smul_right]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dilated (a : ℝ) (f : PhaseMoment.Field E) : PhaseMoment.Field E :=
  fun t x p => (a^3)⁻¹ • f t x (a⁻¹ • p)

theorem test_scale (p : 0 < a) (R : ℝ) (f : PhaseMoment.Field E) (g : Space → E →L[ℝ] ℝ)
    (t : ℝ) : PhaseMoment.tested (a*R) (dilated a f) g t = PhaseMoment.tested R f g t := by
  have m : MeasurableEmbedding (Prod.map (@id Space) (fun v : Space => a • v)) :=
    ((MeasurableEquiv.refl Space).prodCongr
      (Homeomorph.smulOfNeZero a p.ne').toMeasurableEquiv).measurableEmbedding
  let h := fun z : Space × Space => g z.1 (f t z.1 (a⁻¹ • z.2))
  have e := m.integral_map (μ:=(volume : Measure Space).prod (PhaseMoment.cap R)) h
  rw [product_scale _ p,integral_smul_measure,ENNReal.toReal_ofReal (by positivity)] at e
  unfold PhaseMoment.tested
  simpa only [dilated,h,Prod.map,id_eq,inv_smul_smul₀ p.ne',map_smul,
    integral_smul] using e

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
