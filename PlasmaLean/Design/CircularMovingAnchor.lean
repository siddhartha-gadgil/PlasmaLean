/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingJets

/-! # A balanced anchor with unchanged momentum curvature -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData








namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)


def anchorH (a : ℝ) : SliceHam := fun z w =>
  S.H z w - S.H z (w.1,0) + w.2*((a:ℂ)-S.V z (w.1,0))

def anchorV (a : ℝ) : SliceHam := fun z w =>
  S.V z w + ((a:ℂ)-S.V z (w.1,0))

theorem anchor_jet {v : Angles} {y : ℝ} (h : S.StraightAt y v) (a : ℝ) :
    S.anchorH a v (v.1,0) = 0 ∧ S.anchorV a v (v.1,0) = (a:ℂ) ∧
    fderiv ℂ (S.anchorV a v) (v.1,0) (0,1) = S.twistCoef v ∧
    DifferentiableAt ℂ (S.anchorV a v) (v.1,0) := by
  obtain ⟨_,_,dv,dc⟩ := S.coefficients h
  let pr := fun w : Angles => (w.1,(0:ℂ))
  have dp : HasFDerivAt pr (ContinuousLinearMap.fst ℂ ℂ ℂ |>.prod 0) (v.1,0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
  have d := dv.hasFDerivAt
  have e := d.comp (v.1,0) (f := pr) dp
  have k := d.add (e.const_sub (a:ℂ))
  refine ⟨by simp [anchorH],by simp [anchorV],?_,k.differentiableAt⟩
  rw [show S.anchorV a v = S.V v + (fun w => (a:ℂ) - (S.V v ∘ pr) w) from rfl,k.fderiv]
  simp [dc]
  exact map_zero _

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
