/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFHalf

/-! # Reflection preserves weak divergence with zero normal trace -/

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
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

theorem mirror_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : Space → E) (x v : Space) :
    fderiv ℝ (φ ∘ mirror) x v = fderiv ℝ φ (mirror x) (mirror v) := by
  by_cases d : DifferentiableAt ℝ φ (mirror x)
  · rw [(d.hasFDerivAt.comp x mirror.hasFDerivAt).fderiv]
    rfl
  have n : ¬ DifferentiableAt ℝ (φ ∘ mirror) x := by
    intro e
    apply d
    have a : DifferentiableAt ℝ (φ ∘ mirror) (mirror (mirror x)) := by simpa
    simpa [Function.comp_def] using (a.comp (mirror x) mirror.hasFDerivAt.differentiableAt)
  rw [fderiv_zero_of_not_differentiableAt n,fderiv_zero_of_not_differentiableAt d]
  rfl

theorem Div.reflect {u : Space → Space} {d : Space → ℝ} (h : Div H u d) :
    Div univ (flip u) (even d) := by
  intro φ c k
  rw [setIntegral_univ]
  apply pair_zero
  · refine Eq.trans ?_ (h φ c k)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
    rw [flip_in hx,even_in hx]
  · refine Eq.trans ?_ (h (φ ∘ mirror) (c.comp mirror.contDiff)
      (k.comp_homeomorph mirror.toHomeomorph))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem open_H.measurableSet] with x hx
    rw [flip_out hx,even_out hx,mirror_chain]
    rfl

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
