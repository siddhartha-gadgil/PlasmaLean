/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnchorTrial

/-! # Lipschitz phases cannot avoid the critical set -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}

private theorem phase_ramp (a : ℝ) (ha : a < 1) (m : ℝ) :
    ∃ (P : ℝ → ℝ) (L : NNReal) (l : ℝ), LipschitzWith L P ∧ m < l ∧
      (∀ t, P (t+2*π) = P t+l) ∧ ∀ t, cos t < a → ∀ᶠ u in 𝓝 t, P u = P t := by
  let f := fun t => max 0 (cos t-a)
  have cf : Continuous f := by unfold f; fun_prop
  have per : Function.Periodic f (2*π) := fun t => by simp [f]
  let I := ∫ x in (0:ℝ)..2*π, f x
  have pi : 0 < I := intervalIntegral.integral_pos two_pi_pos cf.continuousOn
    (fun x _ => le_max_left _ _) ⟨0,left_mem_Icc.mpr two_pi_pos.le,
      lt_of_lt_of_le (by simpa using sub_pos.mpr ha : 0 < cos 0-a) (le_max_right _ _)⟩
  let b := (|m|+1)/I
  have pb : 0 < b := by unfold b; positivity
  let P := fun t => b*(∫ x in (0:ℝ)..t, f x)
  have d (t) : HasDerivAt P (b*f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).const_mul b
  have df : Differentiable ℝ P := fun t => (d t).differentiableAt
  refine ⟨P,⟨b*(1+|a|),by positivity⟩,b*I,?_,?_,?_,?_⟩
  · apply lipschitzWith_of_nnNorm_deriv_le df
    intro t
    change ‖deriv P t‖ ≤ b*(1+|a|)
    rw [(d t).deriv,Real.norm_of_nonneg (mul_nonneg pb.le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (max_le (by positivity)
      (by linarith [cos_le_one t,neg_le_abs a])) pb.le
  · unfold b
    rw [div_mul_cancel₀ _ pi.ne']
    linarith [le_abs_self m]
  · intro t
    unfold P
    rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 t)
      (cf.intervalIntegrable t (t+2*π)),per.intervalIntegral_add_eq t 0,zero_add,mul_add]
  intro t ht
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp
    (continuous_cos.continuousAt.preimage_mem_nhds (gt_mem_nhds ht))
  filter_upwards [Metric.ball_mem_nhds t pr] with u hu
  apply (convex_ball t r).is_const_of_fderivWithin_eq_zero df.differentiableOn _ hu
    (Metric.mem_ball_self pr)
  intro x hx
  have e : f x = 0 := max_eq_left (sub_nonpos.mpr (show cos x < a from sub hx).le)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,(d x).hasFDerivAt.fderiv,e]
  simp

theorem CriticalAnchor.grid (h : CriticalAnchor A m q)
    (px : ∀ x t, A (x+2*π,t) = A (x,t)) (pt : ∀ x t, A (x,t+2*π) = A (x,t))
    (k n : ℤ) : CriticalAnchor A m (q+(k • (2*π),n • (2*π))) := by
  rcases q with ⟨x,t⟩
  intro F per d dp
  rw [Prod.mk_add_mk,per.grid_slack px pt]
  exact h F per d dp

theorem anchor_reduce (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (h : CriticalAnchor A m q)
    {f : ℝ × ℝ → ℝ} (fx : ∀ x t, f (x+2*π,t) = f (x,t))
    (ft : ∀ x t, f (x,t+2*π) = f (x,t)) :
    ∃ y ∈ Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π), CriticalAnchor A m y ∧ f y = f q := by
  rcases q with ⟨x,t⟩
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hk hn
  have ex : Function.Periodic (fun a => f (a,t-n • (2*π))) (2*π) := fun a => fx a _
  have et : Function.Periodic (fun b => f (x,b)) (2*π) := fun b => ft x b
  refine ⟨_,⟨Ico_subset_Icc_self hk,Ico_subset_Icc_self hn⟩,?_,
    (ex.sub_zsmul_eq (x := x) k).trans (et.sub_zsmul_eq (x := t) n)⟩
  simpa [Prod.mk_add_mk,sub_eq_add_neg] using h.grid px pt (-k) (-n)

theorem anchor_closed (A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space) (m : ℝ) :
    IsClosed {q | CriticalAnchor A m q} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro q nq
  change ¬ CriticalAnchor A m q at nq
  unfold CriticalAnchor at nq
  push Not at nq
  obtain ⟨G,g,d,dp,sl⟩ := nq
  exact mem_of_superset ((Slack.open_set A G d).mem_nhds sl)
    (fun _ sx hx => hx G g d dp sx)

theorem anchor_phase (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (best : IsGreatest {a | Allowed A a} m)
    {L : NNReal} (lg : LipschitzWith L G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+2*π) :
    ∃ q, CriticalAnchor A m q ∧ cos (G q) = 1 := by
  let f := fun q => cos (G q)
  have fx : ∀ x t, f (x+2*π,t) = f (x,t) := by simp [f,gx]
  have ft : ∀ x t, f (x,t+2*π) = f (x,t) := by simp [f,gt]
  have cf : Continuous f := continuous_cos.comp lg.continuous
  obtain ⟨p,hp⟩ := critical_anchor px pt best
  obtain ⟨y,hy,cy,_⟩ := anchor_reduce px pt hp fx ft
  have cp := ((isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod (isCompact_Icc (a := (0:ℝ)) (b := 2*π))).inter_right (anchor_closed A m)
  obtain ⟨z,hz,maxi⟩ := cp.exists_isMaxOn ⟨y,hy,cy⟩ cf.continuousOn
  refine ⟨z,hz.2,(cos_le_one _).antisymm ?_⟩
  by_contra! small
  obtain ⟨a,za,a1⟩ := exists_between small
  obtain ⟨P,K,l,lp,ml,period,flat⟩ := phase_ramp a a1 m
  have safe (q) (out : q ∉ {x | a ≤ f x}) : SafeAt A (P ∘ G) q := by
    have e := lg.continuous.continuousAt.eventually (flat (G q) (lt_of_not_ge out))
    refine ⟨_,e,?_⟩
    intro x hx w hw M hm
    change P (G x) = P (G q) at hx
    change P (G w) = P (G q) at hw
    rw [Function.comp_apply,Function.comp_apply,hx,hw,sub_self]
    exact (norm_nonneg _).trans (hm x (left_mem_segment ℝ x w))
  obtain ⟨q,hq,cq⟩ := anchor_trial px pt best (isClosed_le continuous_const cf)
    (fun x t => by simp [fx]) (fun x t => by simp [ft]) safe (lp.comp lg)
    (fun x t => by simp [gx]) (fun x t => by simp [gt,period]) ml
  obtain ⟨w,hw,cw,e⟩ := anchor_reduce px pt cq fx ft
  exact za.not_ge ((show a ≤ f q from hq).trans (e.symm.le.trans (maxi ⟨hw,cw⟩)))

theorem anchor_phase_surjective (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (best : IsGreatest {a | Allowed A a} m)
    {L : NNReal} (lg : LipschitzWith L G)
    (gx : ∀ x t, G (x+2*π,t) = G (x,t)) (gt : ∀ x t, G (x,t+2*π) = G (x,t)+2*π)
    (u : ℝ) : ∃ q, CriticalAnchor A m q ∧ G q = u := by
  obtain ⟨⟨x,t⟩,h,e⟩ := anchor_phase px pt best (lg.sub (LipschitzWith.const u))
    (fun x t => by simp [gx]) (fun x t => by simp [gt]; ring)
  obtain ⟨n,hn⟩ := (cos_eq_one_iff _).mp e
  have per : Function.Periodic (fun r => G (x,r)-r) (2*π) := by
    intro r
    simp [gt]
  refine ⟨(x,t-n • (2*π)),by simpa [Prod.mk_add_mk,sub_eq_add_neg] using h.grid px pt 0 (-n),?_⟩
  have d := per.sub_zsmul_eq (x := t) n
  change G (x,t-n • (2*π)) - (t-n • (2*π)) = G (x,t)-t at d
  change (n:ℝ)*(2*π) = G (x,t)-u at hn
  rw [zsmul_eq_mul] at d ⊢
  linarith

theorem anchor_section (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (best : IsGreatest {a | Allowed A a} m)
    (u : ℝ) : ∃ x, CriticalAnchor A m (x,u) := by
  obtain ⟨⟨x,t⟩,h,e⟩ := anchor_phase_surjective px pt best LipschitzWith.prod_snd
    (fun _ _ => rfl) (fun _ _ => rfl) u
  change t = u at e
  exact ⟨x,e ▸ h⟩

end PlasmaLean.Circular.Construction.Flow
