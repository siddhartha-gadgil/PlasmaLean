/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxDevice

/-! # Gauss formula for the derivative of a translated probe -/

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

def volumeAt (D : Set Space) (g : Space → ℝ) (v : Space) (u : ℝ) :=
  ∫ x in D, g (x + u • v)

theorem derivative {g : Space → ℝ} (c : ContDiff ℝ 1 g) (k : HasCompactSupport g)
    (v : Space) (u : ℝ) :
    HasDerivAt (volumeAt D g v) (-(∫ q, b.sample g u v q ∂cellMeasure)) u := by
  have a : ContDiff ℝ 1 (fun y => g (y+u • v)) := c.comp (contDiff_id.add contDiff_const)
  have eq : (∫ x in D, fderiv ℝ g (x+u • v) v) =
      -(∫ q, b.sample g u v q ∂cellMeasure) := by
    refine Eq.trans ?_ (b.gauss _ a v)
    apply integral_congr_ae
    filter_upwards with x
    have t := ((c.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜:=ℝ) x).add_const (u • v))).fderiv
    simpa only [id_eq,Function.comp_def,ContinuousLinearMap.comp_id] using
      (congrArg (fun f : Space →L[ℝ] ℝ => f v) t).symm
  rw [← eq]
  obtain ⟨M,m⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv one_ne_zero)
  have cf := b.regular.bd.isCompact_closure.measure_lt_top (μ:=volume)
  have i : volume D ≠ ⊤ := ((measure_mono subset_closure).trans_lt cf).ne
  let f := fun (a : ℝ) (x : Space) => g (x+a • v)
  let f' := fun (a : ℝ) (x : Space) => fderiv ℝ g (x+a • v) v
  have cg (s) : Continuous (f s) := c.continuous.comp (continuous_id.add continuous_const)
  have cd (s) : Continuous (f' s) :=
    ((c.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)).clm_apply
      continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=f') (x₀:=u) (μ:=volume.restrict D) univ_mem
    (.of_forall fun y => (cg y).aestronglyMeasurable)
    (((cg u).continuousOn.integrableOn_compact b.regular.bd.isCompact_closure).mono_set
      subset_closure) (cd u).aestronglyMeasurable ?_
      (integrableOn_const (C:=M*‖v‖) i) ?_).2
  · exact ae_of_all _ fun x y _ => le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (m _) (norm_nonneg v))
  exact ae_of_all _ fun x y _ => (c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y
    (((hasDerivAt_id' y).smul_const v).const_add x |>.congr_deriv (one_smul ℝ v))

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
