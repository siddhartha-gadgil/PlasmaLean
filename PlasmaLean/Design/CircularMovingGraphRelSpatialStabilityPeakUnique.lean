/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpDirection
public import PlasmaLean.Design.CircularPersistStraight
public import PlasmaLean.Design.CircularJumpSign
public import PlasmaLean.Design.CircularGapSign

/-! # Rigidity of the outer pressure trace with prescribed meridional period -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open scoped RealInnerProductSpace


namespace TraceRigidity

variable {K B : Map3} {t x y r s b : ℝ}
    (a : WindingTrace K B t x r b) (d : WindingTrace K B t y s b)

theorem pair (q : Plane) :
    ⟪d.X q-a.X q,a.X q⟫ = -(‖d.X q-a.X q‖^2)/2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real]
  linarith [a.jump q,d.jump q]

theorem dual (q v : Plane) :
    fderiv ℝ (d.F-a.F) q v = ⟪d.X q-a.X q,fderiv ℝ K q v⟫ := by
  rw [inner_sub_left,d.dual,a.dual,fderiv_sub (d.af q trivial).differentiableAt
    (a.af q trivial).differentiableAt]
  rfl

theorem period_le (pr : 0 < r) : d.c ≤ a.c := by
  have cf : ContDiff ℝ 1 (d.F-a.F) := d.af.contDiff.sub a.af.contDiff
  have fa (u v : ℝ) : (d.F-a.F) (u+2*π,v) = (d.F-a.F) (u,v)+2*π*0 := by
    simp [d.fx,a.fx]
  have fu (u v : ℝ) : (d.F-a.F) (u,v+2*π) = (d.F-a.F) (u,v)+2*π*(d.c-a.c) := by
    simp only [Pi.sub_apply,d.fu,a.fu]
    ring
  obtain ⟨q,h⟩ := CoilControl.tilt_critical cf a.aa.contDiff fa fu a.px a.pu
  obtain ⟨v,w,pw,flow,_⟩ := a.flow q
  specialize h (v,w)
  rw [dual,flow,pair,zero_mul,zero_add] at h
  by_contra! e
  linarith [mul_pos (sub_pos.mpr e) (pr.trans_le pw),sq_nonneg ‖d.X q-a.X q‖]

/-- Equality of the vector traces uses the positive branch and the pressure and
period data. No irrationality or equality of the angular frequencies is needed. -/
theorem unique (pr : 0 < r) (ps : 0 < s) (ak : AnalyticOnNhd ℝ K univ) : d.X = a.X := by
  have e := le_antisymm (period_le a d pr) (period_le d a ps)
  obtain ⟨g,ag,right,left⟩ := labels a
  obtain ⟨px,pu⟩ := jump_inverse_periods a left right
  let F := (d.F-a.F) ∘ relabel g
  have ar : AnalyticOnNhd ℝ (relabel g) univ :=
    fun q _ => (ag q trivial).prod analyticAt_snd
  have c : ContDiff ℝ 1 F := (d.af.contDiff.sub a.af.contDiff).comp ar.contDiff
  have u (x y : ℝ) : F (x+2*π,y) = F (x,y) := by
    simp [F,relabel,px,a.fx,d.fx]
  have v (x y : ℝ) : F (x,y+2*π) = F (x,y) := by
    simp [F,relabel,pu,a.fu,d.fu,e]
  have slope (q : Plane) : ∃ w > 0, fderiv ℝ F q (x,1) =
      w⁻¹ * (-(‖d.X (relabel g q)-a.X (relabel g q)‖^2)/2) := by
    obtain ⟨w,pw,h⟩ := straight a pr ak ag right q
    refine ⟨w,pr.trans_le pw,?_⟩
    have ad := (ar q trivial).differentiableAt
    rw [fderiv_comp q (ak _ trivial).differentiableAt ad] at h
    unfold F
    rw [fderiv_comp q ((d.af _ trivial).differentiableAt.sub
      (a.af _ trivial).differentiableAt) ad,ContinuousLinearMap.comp_apply,dual,
      ← ContinuousLinearMap.comp_apply,h,real_inner_smul_right,pair]
  have z := CoilControl.sign_rigidity c u v (x,1) (fun q => by
    obtain ⟨w,p,h⟩ := slope q
    rw [h]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  funext p
  let q : Plane := (a.A p,p.2)
  obtain ⟨w,pw,h⟩ := slope q
  rw [z,show relabel g q = p from Prod.ext (left p) rfl] at h
  have k := (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero pw.ne')
  simpa [div_eq_zero_iff,sub_eq_zero] using k

end TraceRigidity

end PlasmaLean.Circular.Construction.Flow.Persist
