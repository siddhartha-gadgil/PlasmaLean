/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianFlat

/-! # Passing nonnegative first-order energy bounds through finite sums -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

theorem integral_limit {c : ℝ} {g : Finset FaceMode → BoxPoint → ℝ} {f : BoxPoint → ℝ}
    {K : Set BoxPoint} (cp : IsCompact K) (m : Continuous f)
    (d : ∀ S, Continuous (g S)) (n : ∀ S x, 0 ≤ g S x)
    (p : ∀ x, Tendsto (fun S => g S x) atTop (𝓝 (f x)))
    (h : ∀ S, (∫ x in K, g S x) ≤ c) :
    (∫ x in K, f x) ≤ c := by
  have t (x) : 0 ≤ f x := ge_of_tendsto (p x) (Eventually.of_forall (fun S => n S x))
  let a := fun S x => min (g S x) (f x)
  have r (S) : Continuous (a S) := (d S).min m
  have l : Tendsto (fun S => ∫ x in K, a S x) atTop (𝓝 (∫ x in K, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun S => (r S).aestronglyMeasurable)
      (Eventually.of_forall fun S => Eventually.of_forall fun x => ?_)
      (m.continuousOn.integrableOn_compact cp) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (show 0 ≤ a S x from le_min (n S x) (t x))]
      exact min_le_right _ _
    · simpa only [min_self] using (p x).min (tendsto_const_nhds (x := f x))
  exact le_of_tendsto l (Eventually.of_forall fun S =>
    (integral_mono ((r S).continuousOn.integrableOn_compact cp)
      ((d S).continuousOn.integrableOn_compact cp) (fun x => min_le_left _ _)).trans (h S))

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
