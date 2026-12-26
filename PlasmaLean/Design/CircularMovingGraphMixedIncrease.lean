/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedJet

/-! # One order of Cartesian regularity from angular jets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift


open scoped ContDiff

variable {U K : Set Space} {P Q R : AmbientShift} {v w z : gradientSpace U}
  (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
  (inq : ∀ t, Q.move t '' U = U)


variable {n : ℕ} {V : Set Space}

theorem transportTest_smooth (P : AmbientShift) {Z : Space → Space} (c : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (P.transportTest Z) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ P.generator) := P.generator_regular.fderiv_right (by simp)
  have b : ContDiff ℝ ∞ (fieldDiv P.generator) := by
    unfold fieldDiv divOp
    fun_prop
  exact ((b.smul c).add ((c.fderiv_right (by simp)).clm_apply P.generator_regular)).sub
    (d.clm_apply c)

theorem scalarRate_window (P : AmbientShift) {Z : Space → Space}
    (c : ContDiff ℝ ∞ Z) (a : VectorH V n v) (b : VectorH V n w) :
    WindowH V n (P.scalarRate Z v w) :=
  (a.row (P.transportTest_smooth c)).add (b.row c)

theorem fluxRate_window (P Q : AmbientShift) (T : Space) {A : Space → Space →L[ℝ] Space}
    (ca : ContDiff ℝ ∞ A) (a : VectorH V n v) (b : VectorH V n w) (d : VectorH V n z) :
    WindowH V n (P.fluxRate Q T A (fun _ => 0) v w z) := by
  have c : ContDiff ℝ ∞ (gradient (P.frameVolume Q T)) :=
    (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((P.frameVolume_regular Q T).fderiv_right (by simp))
  have y : ContDiff ℝ ∞ (fun x => cross (Q.generator x) T) :=
    (crossBilinear.contDiff.comp Q.generator_regular).clm_apply contDiff_const
  have x : ContDiff ℝ ∞ (fun p => cross T (P.generator p)) :=
    (crossBilinear T).contDiff.comp P.generator_regular
  unfold fluxRate
  simp only [mul_zero,zero_add]
  exact ((a.row (dualRow_smooth ca c)).sub
    (P.scalarRate_window (dualRow_smooth ca y) a b)).sub
    (Q.scalarRate_window (dualRow_smooth ca x) a d)

include mu inv

/-- The angular orbit derivative is the represented full derivative of the
contraction, with its component specified for subsequent differentiation. -/
theorem contraction_weakD (h : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (T : Space) : WeakD U (fun x => ⟪P.generator x,v.val x⟫) (fun x => ⟪T,w.val x⟫) T := by
  intro φ c k sub
  let Y := fun x => φ x • T
  have s : tsupport Y ⊆ U := by
    refine Subset.trans (closure_mono ?_) sub
    intro x hx
    contrapose hx
    simp only [Function.mem_support,not_ne_iff] at hx ⊢
    simp [Y,hx]
  have cs : ContDiff ℝ 1 φ := c.of_le (by norm_num)
  have cy : ContDiff ℝ 1 Y := cs.smul contDiff_const
  have ky : HasCompactSupport Y := show HasCompactSupport (φ • fun _ => T) from k.smul_right
  have e (x) : fieldDiv Y x = fderiv ℝ φ x T := by
    unfold Y
    rw [fieldDiv_smul (cs.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp [fieldDiv,divOp,QSRank.along]
  have r := P.weak_contraction mu inv cy ky s h
  simp_rw [e] at r
  simp only [Y,real_inner_smul_left] at r
  rw [r,neg_neg]

theorem contraction_window (_ck : IsCompact K)
    (h : HasDerivAt (fun t => P.pullGradient U t v) w 0) (b : VectorH (U ∩ K) n w) :
    WindowH (U ∩ K) (n+1) (fun x => ⟪P.generator x,v.val x⟫) := by
  have m : WindowL2 U (fun x => ⟪P.generator x,v.val x⟫) :=
    fun _ cp => row_mem cp P.generator_regular.continuous v
  refine WindowH.of_derivatives (m.restrict inter_subset_left) (fun T => ?_)
  exact ⟨_,b T,(contraction_weakD mu inv h T).restrict_eq mu inter_subset_left (fun _ _ => rfl)⟩

include inq

/-- One additional Cartesian order follows from the two angular jets at order n
when the original field is solenoidal. -/
theorem vectorH_succ (ck : IsCompact K)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,P.angularNormal Q x⟫ ≠ 0)
    (div : WeakDiv (fun _ => ContinuousLinearMap.id ℝ Space) (fun _ => 0) v)
    (hw : HasDerivAt (fun t => P.pullGradient U t v) w 0)
    (hz : HasDerivAt (fun t => Q.pullGradient U t v) z 0)
    (a : VectorH (U ∩ K) n v) (b : VectorH (U ∩ K) n w) (d : VectorH (U ∩ K) n z) :
    VectorH (U ∩ K) (n+1) v := by
  have cn := P.angularNormal_smooth Q
  apply vectorH_frame mu ck P.generator_regular Q.generator_regular cn nz
    (contraction_window mu inv ck hw b) (contraction_window mu inq ck hz d)
  refine WindowH.of_derivatives (a.row cn).mem (fun T => ?_)
  let I := fun _ : Space => ContinuousLinearMap.id ℝ Space
  refine ⟨_,P.fluxRate_window Q T (show ContDiff ℝ ∞ I from contDiff_const) a b d,?_⟩
  have e : WeakD U (fun x => ⟪P.angularNormal Q x,v.val x⟫)
      (P.fluxRate Q T I (fun _ => 0) v w z) T :=
    fun _ c k sub => P.weak_flux Q T mu inv inq contDiff_const continuous_const div hw hz c k sub
  exact e.restrict_eq mu inter_subset_left (fun _ _ => rfl)

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
