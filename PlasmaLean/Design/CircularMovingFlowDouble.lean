/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFlowLeg

/-! # Doubling the travel interval with a controlled loss of radius -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy




open Travel



def safeRadius (r M ε : ℝ) := min (r/2) (ε / (2*M/(r/2)+1))

theorem safeRadius_pos {r M ε : ℝ} (pr : 0 < r) (pm : 0 < M) (pe : 0 < ε) :
    0 < safeRadius r M ε := by unfold safeRadius; positivity

theorem safe_map {U E : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {r M ε : ℝ} {u : U} {e : E} {G : U → E}
    (pr : 0 < r) (pm : 0 < M) (an : AnalyticOnNhd ℂ G (ball u r))
    (bd : ∀ p ∈ ball u r, ‖G p - e‖ ≤ M) (ctr : G u = e) :
    MapsTo G (ball u (safeRadius r M ε)) (ball e ε) := by
  have ag : AnalyticOnNhd ℂ (fun z => G z-e) (ball u r) :=
    fun z hz => (an z hz).sub analyticAt_const
  have d (z) (hz : z ∈ ball u (r/2)) : ‖fderiv ℂ G z‖ ≤ 2*M/(r/2) := by
    simpa only [fderiv_sub_const] using ball_derivative (half_pos pr) ag bd
      (y := z) (by rwa [sub_half])
  intro z hz
  obtain ⟨h,b⟩ := lt_min_iff.mp (mem_ball.mp hz)
  have q := (convex_ball u (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (an p (ball_subset_ball (half_le_self pr.le) hp)).differentiableAt)
    d (mem_ball_self (half_pos pr)) h
  rw [← dist_eq_norm,← dist_eq_norm,ctr] at q
  rw [lt_div_iff₀ (by positivity)] at b
  exact mem_ball.mpr (by linarith [dist_nonneg (x := z) (y := u)])

private def halve (p : Point × ℂ) := (p.1,p.2/2)

private theorem halve_eq (y : ℝ → Plane) (a b : ℝ) :
    halve (legArg y a b) = legArg y a ((a+b)/2) := by
  simp [halve,legArg]; ring

private theorem halve_le (p q : Point × ℂ) : dist (halve p) (halve q) ≤ dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [halve]
  refine max_le_max le_rfl ?_
  rw [dist_eq_norm,dist_eq_norm,← sub_div,norm_div]
  norm_num


variable {V : Space → Space} {C r M a b : ℝ} {y : ℝ → Plane}

theorem double_leg (pr : 0 < r) (pm : 0 < M)
    (h : ControlledLeg V C y a b)
    (first : FlowLeg V C y a ((a+b)/2) r M)
    (second : FlowLeg V C y ((a+b)/2) b r M) :
    FlowLeg V C y a b (safeRadius r M r) M := by
  obtain ⟨G,ag,bg,eg⟩ := first
  obtain ⟨H,ah,bh,eh⟩ := second
  let m := (a+b)/2
  let L := fun p : Point × ℂ => (G (halve p),p.2/2)
  have mid (x y : ℝ) : (x+y)/2 ∈ uIcc x y := by
    rcases le_total x y with e|e
    · rw [uIcc_of_le e]; exact ⟨by linarith,by linarith⟩
    · rw [uIcc_of_ge e]; exact ⟨by linarith,by linarith⟩
  have fst {w u v} (hw : ControlledLeg V C w u v) : ControlledLeg V C w u ((u+v)/2) :=
    fun _ ht => hw _ (uIcc_subset_uIcc left_mem_uIcc (mid _ _) ht)
  have snd {w u v} (hw : ControlledLeg V C w u v) : ControlledLeg V C w ((u+v)/2) v :=
    fun _ ht => hw _ (uIcc_subset_uIcc (mid _ _) right_mem_uIcc ht)
  have inner {p} (hp : p ∈ ball (legArg y a b) (safeRadius r M r)) :
      halve p ∈ ball (legArg y a m) (safeRadius r M r) := by
    unfold m
    rw [← halve_eq]
    exact (halve_le _ _).trans_lt hp
  have le : safeRadius r M r ≤ r := (min_le_left _ _).trans (half_le_self pr.le)
  have send {p} (hp : p ∈ ball (legArg y a b) (safeRadius r M r)) :
      L p ∈ ball (legArg y m b) r := by
    have i := inner hp
    have one := safe_map pr pm ag bg (eg (fst h) (mem_ball_self pr)) i
    have two := (max_lt_iff.mp (show max _ _ < _ from by
      rw [mem_ball,Prod.dist_eq] at i; exact i)).2.trans_le le
    have dur : b-m = m-a := by unfold m; ring
    rw [mem_ball,Prod.dist_eq]
    change max (dist _ _) (dist (p.2/2) ((b-m:ℝ) : ℂ)) < _
    rw [dur]
    exact max_lt one two
  refine ⟨H ∘ L,fun p hp => ?_,fun p hp => bh _ (send hp),?_⟩
  · have av : AnalyticAt ℂ halve p := analyticAt_fst.prod (analyticAt_snd.div_const)
    have al : AnalyticAt ℂ L p :=
      ((ag _ (ball_subset_ball le (inner hp))).comp av).prod (analyticAt_snd.div_const)
    exact (ah _ (send hp)).comp al
  intro w u v hw arg
  have e : L (legArg w u v) = legArg w ((u+v)/2) v := by
    have i := inner arg
    rw [halve_eq] at i
    unfold L
    rw [halve_eq,eg (fst hw) (ball_subset_ball le i)]
    simp [legArg]; ring
  have k := send arg
  rw [e] at k
  rw [Function.comp_apply,e]
  exact eh (snd hw) k

end Persist
end PlasmaLean.Circular.Construction.Flow
