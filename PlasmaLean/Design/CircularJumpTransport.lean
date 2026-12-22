/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpHessian
public import PlasmaLean.Design.CircularJumpPropagation
public import PlasmaLean.Design.CircularJumpDual

/-! # Propagation of equal momentum along a seed trajectory -/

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

theorem line_transport {K B X : Map3} {G : Label} {a : Plane → ℝ}
    (ck : ContDiff ℝ 2 K) (cb : ContDiff ℝ 1 B) (cx : ContDiff ℝ 1 X)
    (cg : ContDiff ℝ 2 G)
    (dual : ∀ q v, ⟪(X-B) q,fderiv ℝ K q v⟫ = fderiv ℝ G q v)
    (en : ∀ q, ‖X q‖^2 = ‖B q‖^2) (z u : Plane) (ca : Continuous a)
    (vel : ∀ q, fderiv ℝ K q u = a q • B q)
    (L : Plane → Momentum →L[ℝ] Space) (cl : Continuous L)
    (lift : ∀ q, L q (fderiv ℝ G q) = (X-B) q)
    (hz : X z = B z) : ∀ t : ℝ, X (z + t • u) = B (z + t • u) := by
  let p := fun t : ℝ => z + t • u
  have dp (t) : HasDerivAt p u t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const u).const_add z)
  let M := fun q => fderiv ℝ (fderiv ℝ K) q u - a q • fderiv ℝ X q
  let T : Plane → Momentum →L[ℝ] Momentum := fun q =>
    (ContinuousLinearMap.compL ℝ Plane Space ℝ).flip (M q) |>.comp ((innerSL ℝ).comp (L q))
  have cm : Continuous M :=
    ((ck.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).sub (ca.smul (cx.continuous_fderiv one_ne_zero))
  have ct : Continuous T := by
    unfold T
    fun_prop
  have dg := (cg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have de (t) := (dg (p t)).hasFDerivAt.comp_hasDerivAt t (dp t)
  have zero : (fderiv ℝ G ∘ p) 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [p,← dual,hz]
  have sol := line_zero_vector (f := fderiv ℝ G ∘ p) (fun t => (de t).differentiableAt)
    (T ∘ p) (ct.comp (continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt)) (by
      intro t
      rw [(de t).deriv]
      refine ContinuousLinearMap.ext fun v => ?_
      change _ = ⟪L (p t) (fderiv ℝ G (p t)), M (p t) v⟫
      rw [lift]
      exact dual_transport ck cb cx cg dual en _ _ _ _ (vel _)) zero
  intro t
  have e := lift (p t)
  rw [show fderiv ℝ G (p t) = 0 from sol t,map_zero,Pi.sub_apply] at e
  exact sub_eq_zero.mp e.symm

end Persist

end PlasmaLean.Circular.Construction.Flow
