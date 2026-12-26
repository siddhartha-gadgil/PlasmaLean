/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedDiv

/-! # A flux identity retaining the divergence residual -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

variable (P : AmbientShift) {U : Set Space}

open scoped ContDiff

variable (Q : AmbientShift) (T : Space) {A : Space → Space →L[ℝ] Space}

variable {φ : Space → ℝ} {v w z : gradientSpace U}

/-- Recover the normal component with a divergence residual, useful when
several fields satisfy a coupled solenoidal constraint. -/
theorem flux_residual (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (ca : ContDiff ℝ 1 A)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0)
    (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (sub : tsupport φ ⊆ U) :
    (∫ x in U, fderiv ℝ φ x T * ⟪P.angularNormal Q x,A x (v.val x)⟫) =
      (∫ x in U, ⟪gradient (φ * P.frameVolume Q T) x,A x (v.val x)⟫) -
      (∫ x in U, φ x * P.fluxRate Q T A (fun _ => 0) v w z x) := by
  let d := P.frameVolume Q T
  let a := dualRow A (fun y => cross (Q.generator y) T)
  let b := dualRow A (fun y => cross T (P.generator y))
  have cd : ContDiff ℝ 2 d := (P.frameVolume_regular Q T).of_le (by simp)
  have cs : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have da : ContDiff ℝ 1 a := dualRow_regular ca
    ((crossBilinear.contDiff.comp (Q.generator_regular.of_le (by simp))).clm_apply contDiff_const)
  have db : ContDiff ℝ 1 b := dualRow_regular ca
    ((crossBilinear.contDiff.comp contDiff_const).clm_apply (P.generator_regular.of_le (by simp)))
  have dn : ContDiff ℝ 1 (dualRow A (P.angularNormal Q)) := dualRow_regular ca
    ((crossBilinear.contDiff.comp (P.generator_regular.of_le (by simp))).clm_apply
      (Q.generator_regular.of_le (by simp)))
  have i1 := weighted_integrable c.continuous k
    (dualRow_regular ca (gradient_test cd).1).continuous v
  have i2 := weighted_integrable (P.angular_cont cs) (P.angular_support k) da.continuous v
  have i3 := weighted_integrable (Q.angular_cont cs) (Q.angular_support k) db.continuous v
  have kt : HasCompactSupport (fun x => fderiv ℝ φ x T) := by
    apply HasCompactSupport.of_support_subset_isCompact (k.fderiv ℝ).isCompact
    intro x hx
    by_contra h
    exact hx (by simp [image_eq_zero_of_notMem_tsupport h])
  have i4 := weighted_integrable ((c.continuous_fderiv (by norm_num)).clm_apply
    (continuous_const (y := T))) kt dn.continuous v
  have j2 := P.scalarRate_integrable c.continuous k da v w
  have j3 := Q.scalarRate_integrable c.continuous k db v z
  have p := P.weak_scalar mu inv cs k sub da hw
  have q := Q.weak_scalar mu inq cs k sub db hz
  have fe := integral_congr_ae (μ := volume.restrict U)
    (Eventually.of_forall fun x => P.frame_product Q T (A := A) cs x (v.val x))
  have eq := fe.symm
  erw [integral_add ((i1.add i2).add i3) i4,integral_add (i1.add i2) i3,
    integral_add i1 i2,p,q] at eq
  simp only [fluxRate,mul_zero,zero_add,mul_sub]
  erw [integral_sub (i1.sub j2) j3,integral_sub i1 j2]
  simp only [dualRow_pair,a,b,d] at eq ⊢
  linarith

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
