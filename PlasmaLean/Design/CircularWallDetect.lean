/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPhaseDeriv
public import PlasmaLean.Design.CircularWallAngularForm
public import PlasmaLean.Design.CircularWallSmoothAngle

/-! # A closed test detecting one angular component -/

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

theorem MatchedSeams.detect {Q : BoxPoint → Space} (m : MatchedSeams Q)
    (cq : ContDiff ℝ 1 Q) (ang : Angles Q)
    (nz : ∀ p ∈ cutBox 1, boxJac cartEquiv Q p ≠ 0)
    (θ : BoxPoint →L[ℝ] ℝ) (hc : Angles (fun p => cos (θ p))) (hs : Angles (fun p => sin (θ p))) :
    ∃ (F : Space → Space) (u : BoxPoint → ℝ), ClosedTest (Q '' cutBox 1) F ∧
      Angles u ∧ (∀ p ∈ cutBox 1, ContDiffAt ℝ 1 u p) ∧
      ∀ p ∈ cutBox 1, ∀ w : BoxPoint, inner ℝ (F (Q p)) (fderiv ℝ Q p w) =
        fderiv ℝ u p w + θ w := by
  obtain ⟨a,b,ca,cb,pos⟩ := m.smooth_angle cq nz θ hc hs θ.contDiff
  let u := fun p => phaseDiff (a (Q p)) (b (Q p)) (θ p)
  have reg (p) (hp : p ∈ cutBox 1) : ContDiffAt ℝ 1 u p := by
    have ha := ((ca.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp cq).contDiffAt (x := p)
    have hb := ((cb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp cq).contDiffAt (x := p)
    have ht : ContDiffAt ℝ 1 θ p := θ.contDiff.contDiffAt
    exact (((hb.mul ht.cos).sub (ha.mul ht.sin)).div ((ha.mul ht.cos).add (hb.mul ht.sin))
      (pos p hp).ne').arctan
  refine ⟨angularField a b,u,angular_closed ca cb ?_,?_,reg,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have h := pos p hp
    by_contra! le
    have za : a (Q p) = 0 := by nlinarith [sq_nonneg (b (Q p))]
    have zb : b (Q p) = 0 := by nlinarith [sq_nonneg (a (Q p))]
    simp [za,zb] at h
  · constructor <;> intro r x y <;> simp only [u,phaseDiff,ang.1,ang.2,hc.1,hc.2,hs.1,hs.2]
  intro p hp w
  let l := fun t : ℝ => p + t • w
  have l0 : l 0 = p := by simp [l]
  have dl : HasDerivAt l w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  have dq := (cq.differentiable one_ne_zero (l 0)).hasFDerivAt.comp_hasDerivAt 0 dl
  have da := (ca.differentiable (by norm_num) (Q (l 0))).hasFDerivAt.comp_hasDerivAt 0 dq
  have db := (cb.differentiable (by norm_num) (Q (l 0))).hasFDerivAt.comp_hasDerivAt 0 dq
  have h := phase_deriv da db (θ.hasFDerivAt.comp_hasDerivAt 0 dl)
    (by simpa only [Function.comp_apply,l0] using pos p hp)
  have du := ((reg _ (show l 0 ∈ cutBox 1 by rwa [l0])).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 dl
  have eq := du.unique h
  simp only [Function.comp_apply,l0] at eq
  rw [eq,sub_add_cancel]
  simp only [angularField,real_inner_smul_left,inner_sub_left,inner_gradient_left]

end Persist

end PlasmaLean.Circular.Construction.Flow
