/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Continuous dual lift for the induced metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

abbrev Momentum := Plane →L[ℝ] ℝ

private theorem sum_continuous {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Plane → E →L[ℝ] F} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => a z + b z) := ha.add hb

theorem dual_lift {K : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (imm : ∀ z, Function.Injective (fderiv ℝ K z)) :
    ∃ L : Plane → Momentum →L[ℝ] Space, Continuous L ∧
      ∀ (F : Label) z, L z (fderiv ℝ F z) = surfaceGrad K F z := by
  let J := fun v : Plane => ContinuousLinearMap.smulRightL ℝ ℝ ℝ Momentum Space
    (ContinuousLinearMap.apply ℝ ℝ v)
  have cx : Continuous (surfaceGrad K Prod.fst) := continuous_iff_continuousAt.mpr
    fun z => (gradient_analytic ak (fun _ _ => analyticAt_fst) imm z trivial).continuousAt
  have cy : Continuous (surfaceGrad K Prod.snd) := continuous_iff_continuousAt.mpr
    fun z => (gradient_analytic ak (fun _ _ => analyticAt_snd) imm z trivial).continuousAt
  refine ⟨fun z => J (1,0) (surfaceGrad K Prod.fst z) + J (0,1) (surfaceGrad K Prod.snd z),
    sum_continuous ((J (1,0)).continuous.comp cx) ((J (0,1)).continuous.comp cy),?_⟩
  intro F z
  change fderiv ℝ F z (1,0) • surfaceGrad K Prod.fst z +
    fderiv ℝ F z (0,1) • surfaceGrad K Prod.snd z = surfaceGrad K F z
  simp [surfaceGrad,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv,div_eq_mul_inv]
  module

end Persist

end PlasmaLean.Circular.Construction.Flow
