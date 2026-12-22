/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadAlignment

/-! # Transport of the difference of two equal-energy potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open scoped RealInnerProductSpace

theorem dual_transport {K B X : Map3} {G : Label}
    (ck : ContDiff ℝ 2 K) (cb : ContDiff ℝ 1 B) (cx : ContDiff ℝ 1 X)
    (cg : ContDiff ℝ 2 G)
    (dual : ∀ q v, ⟪(X-B) q,fderiv ℝ K q v⟫ = fderiv ℝ G q v)
    (en : ∀ q, ‖X q‖^2 = ‖B q‖^2) (q u v : Plane) (a : ℝ)
    (vel : fderiv ℝ K q u = a • B q) :
    fderiv ℝ (fderiv ℝ G) q u v =
    ⟪(X-B) q, fderiv ℝ (fderiv ℝ K) q u v - a • fderiv ℝ X q v⟫ := by
  have dk := (ck.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have dg := (cg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have du : DifferentiableAt ℝ (fun _ : Plane => u) q := differentiableAt_const _
  have dx := cx.differentiable one_ne_zero q
  have db := cb.differentiable one_ne_zero q
  have eq := fderiv_inner_apply ℝ ((cx.sub cb).differentiable one_ne_zero q) (dk.clm_apply du) v
  simp only [Pi.sub_apply] at dual
  simp_rw [dual] at eq
  simp [fderiv_clm_apply dg du,fderiv_clm_apply dk du,vel,
    fderiv_fun_sub dx db] at eq
  have en' : (fun z => ⟪X z,X z⟫) = (fun z => ⟪B z,B z⟫) := by
    ext z
    simp only [real_inner_self_eq_norm_sq,en]
  have e := fderiv_inner_apply ℝ dx dx v
  rw [en',fderiv_inner_apply ℝ db db v,real_inner_comm (B q),real_inner_comm (X q)] at e
  rw [cg.contDiffAt.isSymmSndFDerivAt (by simp) u v,eq,
    ck.contDiffAt.isSymmSndFDerivAt (by simp) v u]
  simp only [Pi.sub_apply,inner_sub_right,inner_sub_left,
    real_inner_smul_right]
  rw [real_inner_comm (B q),real_inner_comm (B q)]
  linear_combination -a/2 * e

end Persist

end PlasmaLean.Circular.Construction.Flow
