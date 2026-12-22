/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCurved

/-! # Normal derivative convention for the second fundamental form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

open scoped RealInnerProductSpace

theorem bend_shape {K n : Map3} (ak : AnalyticOnNhd ℝ K univ)
    (dn : Differentiable ℝ n) (normal : ∀ q v, inner ℝ (fderiv ℝ K q v) (n q) = 0)
    (U : Plane → Plane) (z : Plane) :
    bend K (fun q => -n q) U z = inner ℝ (fderiv ℝ K z (U z)) (fderiv ℝ n z (U z)) := by
  have dk := (ak.fderiv z trivial).differentiableAt
  have du : DifferentiableAt ℝ (fun _ : Plane => U z) z := differentiableAt_const _
  have eq := fderiv_inner_apply ℝ (dk.clm_apply du) (dn z) (U z)
  simp_rw [normal] at eq
  have e : (0:ℝ) = ⟪fderiv ℝ K z (U z),fderiv ℝ n z (U z)⟫ +
      ⟪fderiv ℝ (fderiv ℝ K) z (U z) (U z),n z⟫ := by
    simpa [fderiv_clm_apply dk du] using eq
  rw [bend,inner_neg_right]
  linarith

end Persist

end PlasmaLean.Circular.Construction.Flow
