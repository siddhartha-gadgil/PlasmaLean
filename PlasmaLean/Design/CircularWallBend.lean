/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPairingEnergy

/-! # Normal acceleration in a relabeled tangent frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

def bend (K : Map3) (N : Map3) (U : Plane → Plane) (q : Plane) : ℝ :=
  inner ℝ (fderiv ℝ (fderiv ℝ K) q (U q) (U q)) (N q)

theorem bend_relabel {K N : Map3} {g U V : Plane → Plane}
    (ck : ContDiff ℝ 2 K) (cg : ContDiff ℝ 2 g)
    (normal : ∀ z v, inner ℝ (fderiv ℝ K z v) (N z) = 0)
    (vel : ∀ q, fderiv ℝ g q (U q) = V (g q)) (q : Plane) :
    bend (K ∘ g) (N ∘ g) U q = bend K N V (g q) := by
  have dg := cg.differentiable (by norm_num)
  have dk := ck.differentiable (by norm_num)
  have ddk := (ck.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have ddg := (cg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have e : fderiv ℝ (K ∘ g) = fun p => ((fderiv ℝ K ∘ g) p).comp (fderiv ℝ g p) :=
    funext fun p => fderiv_comp p (dk (g p)) (dg p)
  have d := (((ddk (g q)).hasFDerivAt.comp q (dg q).hasFDerivAt).clm_comp
    (ddg q).hasFDerivAt).fderiv
  unfold bend
  rw [e,d]
  change inner ℝ (fderiv ℝ K (g q) (fderiv ℝ (fderiv ℝ g) q (U q) (U q)) +
    fderiv ℝ (fderiv ℝ K) (g q) (fderiv ℝ g q (U q)) (fderiv ℝ g q (U q))) (N (g q)) = _
  rw [inner_add_left,normal,zero_add,vel]

theorem bend_bound {K N : Map3} {U : Plane → Plane} {q : Plane} (unit : ‖N q‖ ≤ 1) :
    |bend K N U q| ≤ ‖fderiv ℝ (fderiv ℝ K) q‖ * ‖U q‖^2 := by
  let D := fderiv ℝ (fderiv ℝ K) q
  apply (abs_real_inner_le_norm (D (U q) (U q)) (N q)).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) unit).trans
  rw [sq,← mul_assoc]
  exact ((D (U q)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _))

end Persist

end PlasmaLean.Circular.Construction.Flow
