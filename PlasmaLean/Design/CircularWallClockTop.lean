/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSectionChart

/-! # Exterior normal direction at a top point of the section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist




namespace ClockFace
variable (i : ClockFace)


theorem section_top :
    ∃ x : ℝ, (∀ t, (i.sectionCurve t).2 ≤ (i.sectionCurve x).2) ∧
      (deriv i.sectionCurve x).2 = 0 ∧ (deriv i.sectionCurve x).1 ≠ 0 := by
  have c := i.sectionCurve_analytic.continuous.snd
  obtain ⟨x,_,high⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr two_pi_pos.le) c.continuousOn
  have bound (t : ℝ) : (i.sectionCurve t).2 ≤ (i.sectionCurve x).2 := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
    rw [zero_add] at hn
    rw [← i.sectionCurve_period.sub_zsmul_eq (x := t) n]
    exact high (Ico_subset_Icc_self hn)
  have mx : IsLocalMax (fun t => (i.sectionCurve t).2) x := Filter.Eventually.of_forall bound
  have z := mx.hasDerivAt_eq_zero
    (i.sectionCurve_analytic x trivial).differentiableAt.hasDerivAt.snd
  exact ⟨x,bound,z,fun e => i.sectionCurve_regular x (Prod.ext e z)⟩

theorem section_above :
    ∃ x k : ℝ, |k| = 1 ∧ ∀ u, 0 < k*u → ∀ t, (i.sectionCurve t).2 < (i.sectionChart (x,u)).2 := by
  obtain ⟨x,high,_,nz⟩ := i.section_top
  have step (u : ℝ) (p : 0 < u*(deriv i.sectionCurve x).1) (t : ℝ) :
      (i.sectionCurve t).2 < (i.sectionChart (x,u)).2 :=
    (high t).trans_lt (lt_add_of_pos_right _ p)
  rcases lt_or_gt_of_ne nz with n|p
  · refine ⟨x,-1,by simp,fun u hu => step u (mul_pos_of_neg_of_neg (by linarith) n)⟩
  · exact ⟨x,1,abs_one,fun u hu => step u (mul_pos (by simpa using hu) p)⟩

end ClockFace
end Persist

end PlasmaLean.Circular.Construction.Flow
