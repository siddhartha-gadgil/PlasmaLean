/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Change

/-! # The sum of the periods and the six periodic strip norms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s B : ℝ} {f h : Angular} {g l : Labels}

/-- A bound for the sum of the eight nonnegative terms, witnessed by
separate upper bounds for the six suprema on the open strip. -/
def Size (s : ℝ) (g l : Labels) (b : ℝ) :=
  ∃ A W Xa Xu Wa Wu : ℝ,
    ‖g.b-l.b‖ + ‖g.c-l.c‖ + A + W + Xa + Xu + Wa + Wu ≤ b ∧
    ∀ z ∈ strip s, ‖xp g z - xp l z‖ ≤ A ∧ ‖wp g z - wp l z‖ ≤ W ∧
      ‖fderiv ℂ (xp g) z (1,0) - fderiv ℂ (xp l) z (1,0)‖ ≤ Xa ∧
      ‖fderiv ℂ (xp g) z (0,1) - fderiv ℂ (xp l) z (0,1)‖ ≤ Xu ∧
      ‖fderiv ℂ (wp g) z (1,0) - fderiv ℂ (wp l) z (1,0)‖ ≤ Wa ∧
      ‖fderiv ℂ (wp g) z (0,1) - fderiv ℂ (wp l) z (0,1)‖ ≤ Wu

theorem Size.mono {b : ℝ} (h : Size s g l b) (e : b ≤ B) : Size s g l B := by
  obtain ⟨x,w,u,v,y,z,t,r⟩ := h
  exact ⟨x,w,u,v,y,z,t.trans e,r⟩

private theorem xp_deriv {z : Angles} (m : g.Smooth s) (hz : z ∈ strip s) (d : Angles) :
    fderiv ℂ (xp g) z d = fderiv ℂ g.X z d - d.1 := by
  have h := ((m.x z hz).differentiableAt (by norm_num)).hasFDerivAt.fun_sub hasFDerivAt_fst
  exact DFunLike.congr_fun h.fderiv d

private theorem wp_deriv {z : Angles} (m : g.Smooth s) (hz : z ∈ strip s) (d : Angles) :
    fderiv ℂ (wp g) z d = fderiv ℂ g.W z d - g.b*d.1 - g.c*d.2 := by
  have h := (((m.w z hz).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
    (hasFDerivAt_fst.const_mul g.b)).fun_sub (hasFDerivAt_snd.const_mul g.c)
  exact DFunLike.congr_fun h.fderiv d

theorem Change.size (h : Change s g l B) (m : g.Smooth s) (n : l.Smooth s) :
    Size s g l (10*B) := by
  have a := h.first
  have b := h.second
  rw [dist_eq_norm] at a b
  refine ⟨B,B,B,B,B+B,B+B,by linarith,?_⟩
  intro z hz
  have d := h.state z hz
  simp only [dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at d
  have t := h.potential z hz
  rw [dist_eq_norm] at t
  refine ⟨?_,t,?_,?_,?_,?_⟩
  · rw [xp,xp,sub_sub_sub_cancel_right]
    exact d.1
  · rw [xp_deriv m hz,xp_deriv n hz,sub_sub_sub_cancel_right]
    exact d.2.2.1
  · rw [xp_deriv m hz,xp_deriv n hz,sub_sub_sub_cancel_right]
    exact d.2.1
  · simp only [wp_deriv m hz,wp_deriv n hz,mul_one,mul_zero,sub_zero]
    rw [sub_sub_sub_comm]
    exact norm_sub_le_of_le d.2.2.2.2 a
  · simp only [wp_deriv m hz,wp_deriv n hz,mul_one,mul_zero,sub_zero]
    rw [sub_sub_sub_comm]
    exact norm_sub_le_of_le d.2.2.2.1 b

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
