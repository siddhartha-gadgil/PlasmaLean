/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmoothTrace

/-! # Operator-valued reconstruction of Cartesian traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace

/-- Fixing the moving frame vector gives a bounded operator on scalar modes.
The operator depends linearly and continuously on the vector. -/
def scale_operator : VectorModes →L[ℝ] ScalarModes →L[ℝ] VectorModes :=
  (ContinuousLinearMap.piEquivL ℝ ScalarModes (fun _ : Fin 3 => ScalarModes)).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j =>
      (spectral_mul (s := 18) (by norm_num)).flip.comp
        (ContinuousLinearMap.proj j : VectorModes →L[ℝ] ScalarModes)))

/-- Cartesian reconstruction depends differentiably on the graph parameter
in the operator norm on incident data. -/
theorem rebuild_operator {D E : ScalarModes → VectorModes}
    (cd : ContDiffAt ℝ 1 D 0) (ce : ContDiffAt ℝ 1 E 0)
    {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (σ : X →L[ℝ] ScalarModes) {A B : X → G →L[ℝ] ScalarModes}
    (ca : ContDiffAt ℝ 1 A 0) (cb : ContDiffAt ℝ 1 B 0) :
    ∃ T : X → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      ∀ x w, T x w = rebuild D E (σ x) (A x w) (B x w) := by
  have d : ContDiffAt ℝ 1 D (σ 0) := by rwa [map_zero]
  have e : ContDiffAt ℝ 1 E (σ 0) := by rwa [map_zero]
  have s : ContDiffAt ℝ 1 scale_operator (D (σ 0)) := scale_operator.contDiff.contDiffAt
  have t : ContDiffAt ℝ 1 scale_operator (E (σ 0)) := scale_operator.contDiff.contDiffAt
  refine ⟨fun x => (scale_operator (D (σ x))).comp (A x) +
    (scale_operator (E (σ x))).comp (B x),?_,fun x w => rfl⟩
  exact ((s.comp 0 (d.comp 0 σ.contDiff.contDiffAt)).clm_comp ca).add
    ((t.comp 0 (e.comp 0 σ.contDiff.contDiffAt)).clm_comp cb)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
