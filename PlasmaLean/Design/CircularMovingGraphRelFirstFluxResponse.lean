/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxLipschitz

/-! # Surface average for a spherical momentum law -/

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

variable (b : Surface D) {μ : Measure Space} [IsFiniteMeasure μ] {m : ℝ}
    {w : Space → ℝ}

theorem loss_average (s : Spherical μ) (r : Radial w)
    (j : Measurable w) (h : Integrable (fun x => w x * speed m x) μ) :
    (∫ x, w x * b.loss (Profile.speedVector m x) ∂μ) =
      b.area * ((∫ x, w x * speed m x ∂μ)/4) := by
  let f := fun x : Space => fun q : Plane =>
    b.jac q * (w x * outward (b.n q) (Profile.speedVector m x))
  have i : Integrable (Function.uncurry f) (μ.prod cellMeasure) := by
    have l : Measurable (fun p : Space × Plane =>
        w p.1 * outward (b.n p.2) (Profile.speedVector m p.1)) := by
      have n := b.cn.measurable
      unfold outward Profile.speedVector shellK
      fun_prop
    apply (h.norm.mul_prod b.ij).mono'
    · exact (b.ij.comp_snd μ).aestronglyMeasurable.mul l.aestronglyMeasurable
    filter_upwards with p
    change ‖b.jac p.2 * (w p.1 * outward (b.n p.2) (Profile.speedVector m p.1))‖ ≤
      ‖w p.1 * speed m p.1‖ * b.jac p.2
    rw [mul_comm _ (b.jac p.2),norm_mul,Real.norm_of_nonneg (b.positive _).le,
      norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (b.positive _).le
    rw [Real.norm_of_nonneg (show 0 ≤ outward (b.n p.2) (Profile.speedVector m p.1) from
      le_max_right _ _),Real.norm_of_nonneg (show 0 ≤ speed m p.1 from norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (outward_le (b.unit _) _) (norm_nonneg _)
  calc
    _ = ∫ x, (∫ q, f x q ∂cellMeasure) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [loss,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
    _ = ∫ q, (∫ x, f x q ∂μ) ∂cellMeasure := integral_integral_swap i
    _ = _ := by
      rw [area,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with q
      dsimp only [f]
      rw [integral_const_mul]
      exact congrArg (b.jac q * ·) (quarter s r j h (b.unit q))

end Surface

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
