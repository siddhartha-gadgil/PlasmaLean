/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageTest

/-! # Spatial derivatives of convolutions with a local planar density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

def sweep (F k : Y → ℝ) (x : Y) := ∫ y, F y * k (x-y)

variable {a b : ℝ} {F k : Y → ℝ}

theorem sweep_smooth (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) : ContDiff ℝ ∞ (sweep F k) :=
  h.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) j c

theorem sweep_deriv (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x v : Y) :
    fderiv ℝ (sweep F k) x v = sweep F (fun z => fderiv ℝ k z v) x := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have d := h.hasFDerivAt_convolution_right A j (c.of_le (by simp)) x
  change fderiv ℝ (convolution F k A volume) x v = _
  rw [d.fderiv,convolution_precompR_apply A j (h.fderiv ℝ) (c.continuous_fderiv (by simp))]
  rfl

theorem sweep_second (j : LocallyIntegrable F volume) (c : ContDiff ℝ ∞ k)
    (h : HasCompactSupport k) (x v w : Y) :
    fderiv ℝ (fderiv ℝ (sweep F k)) x w v =
      sweep F (fun z => fderiv ℝ (fderiv ℝ k) z w v) x := by
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have d := h.hasFDerivAt_convolution_right A j (c.of_le (by simp))
  have e := (h.fderiv ℝ).hasFDerivAt_convolution_right (A.precompR Y) j
    (c.fderiv_right (by simp)) x
  have r : fderiv ℝ (sweep F k) = convolution F (fderiv ℝ k) (A.precompR Y) volume :=
    funext fun y => (d y).fderiv
  have a := ((c.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ k))).continuous_fderiv one_ne_zero
  rw [r,e.fderiv,convolution_precompR_apply (A.precompR Y) j ((h.fderiv ℝ).fderiv ℝ) a,
    convolution_precompR_apply A j _ (a.clm_apply continuous_const)]
  · rfl
  apply HasCompactSupport.intro ((h.fderiv ℝ).fderiv ℝ).isCompact
  intro y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
