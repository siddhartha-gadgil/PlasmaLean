/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellProjection
public import PlasmaLean.Design.CircularWallPullClosed

/-! # Transport of closed-form moments and minimum norm -/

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

variable {D E : Set Space}

theorem push_integral (cp : IsCompact D) (Φ : Space ≃ₜ Space) (reg : ContDiff ℝ 1 Φ)
    (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) (B F : Space → Space) :
    (∫ x in Φ '' D, inner ℝ (pushField Φ B x) (F x)) =
      ∫ x in D, inner ℝ (B x) ((fderiv ℝ Φ x).adjoint (F (Φ x))) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume cp.measurableSet
    (fun x _ => (reg.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    Φ.injective.injOn]
  apply setIntegral_congr_fun cp.measurableSet
  intro x hx
  dsimp only
  rw [smul_eq_mul,← real_inner_smul_left,push_law B nz x hx,ContinuousLinearMap.adjoint_inner_right]

theorem Moments.push {Φ : Space ≃ₜ Space} (cp : IsCompact D) (reg : ContDiff ℝ 2 Φ)
    (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0) {B V : Space → Space}
    (m : Moments D B V) : Moments (Φ '' D) (pushField Φ B) (pushField Φ V) := by
  intro F hf
  have c : ContDiff ℝ 1 Φ := reg.of_le (by norm_num)
  rw [push_integral cp Φ c nz,push_integral cp Φ c nz,m _ (hf.pull reg)]

theorem ShellProjection.minimizes (cp : IsCompact E) {b v : ShellL2 E}
    (p : ShellProjection E b v) {W : Space → Space} (mw : MemLp W 2 (volume.restrict E))
    (m : Moments E b W) : ‖v‖^2 ≤ ∫ x in E, ‖W x‖^2 := by
  let w := mw.toLp W
  have h : w-v ∈ NullMoments E := by
    apply (null_iff cp _ _).mpr
    intro F hf
    rw [((null_iff cp _ _).mp p.residual) F hf,← m F hf]
    exact integral_congr_ae (mw.coeFn_toLp.mono fun x e => by dsimp only [w]; rw [e])
  have q : ShellProjection E w v := ⟨h,p.normal⟩
  have le := pow_le_pow_left₀ (norm_nonneg _) q.le 2
  refine le.trans_eq ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mw.coeFn_toLp] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun a : Space => ‖a‖^2) hx

end Persist

end PlasmaLean.Circular.Construction.Flow
