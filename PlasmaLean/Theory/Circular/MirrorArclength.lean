/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PlasmaLean.Theory.Contract.TrappedBirthBand

/-! # Converting a mirror well to physical arclength -/

public section
namespace PlasmaLean.Circular
open Filter Set Real
open scoped Topology

open PlasmaLean.Fields PlasmaLean.Contract PlasmaLean.Kinetic.GCLittlejohn

private theorem arc_clock {W : ℝ → ℝ} {l r : ℝ} (lr : l < r)
    (cw : ContinuousOn W (Icc l r)) (pos : ∀ t ∈ Icc l r, 0 < W t) (t : ℝ) :
    ∃ F : ℝ ≃o ℝ, F t = 0 ∧ ∀ x ∈ Icc l r, HasDerivAt F (W x) x := by
  let p := fun x => min r (max l x)
  have cp : Continuous p := by unfold p; fun_prop
  have pm (x : ℝ) : p x ∈ Icc l r :=
    ⟨le_min lr.le (le_max_left _ _),min_le_left _ _⟩
  have c := cw.comp_continuous cp pm
  let F := fun x => ∫ u in t..x, W (p u)
  have df (x : ℝ) : HasDerivAt F (W (p x)) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have mf : StrictMono F := strictMono_of_deriv_pos fun x => by
    rw [(df x).deriv]
    exact pos _ (pm x)
  have ft : F t = 0 := by simp [F]
  obtain ⟨m,hm,low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lr.le) cw
  have hp := pos m hm
  have md (x : ℝ) : HasDerivAt (fun y => F y - W m * (y-t)) (W (p x)-W m) x := by
    simpa using (df x).fun_sub (((hasDerivAt_id' x).sub_const t).const_mul (W m))
  have mono := monotone_of_deriv_nonneg (fun x => (md x).differentiableAt) (fun x => by
    rw [(md x).deriv]
    exact sub_nonneg.mpr (low (pm x)))
  have surj : Function.Surjective F := by
    intro y
    let b := t + y / W m
    have eq : W m * (b-t) = y := by unfold b; rw [add_sub_cancel_left,mul_div_cancel₀ _ hp.ne']
    rcases le_total t b with h|h
    · have le := mono h
      change F t - W m * (t-t) ≤ F b - W m * (b-t) at le
      have e : y ∈ Icc (F t) (F b) := by
        rw [ft]
        rw [ft,sub_self,mul_zero,eq] at le
        exact ⟨eq ▸ mul_nonneg hp.le (sub_nonneg.mpr h),by linarith⟩
      obtain ⟨x,_,hx⟩ := intermediate_value_Icc h cf.continuousOn e
      exact ⟨x,hx⟩
    have le := mono h
    change F b - W m * (b-t) ≤ F t - W m * (t-t) at le
    have e : y ∈ Icc (F b) (F t) := by
      rw [ft]
      rw [ft,sub_self,mul_zero,eq] at le
      exact ⟨by linarith,eq ▸ mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)⟩
    obtain ⟨x,_,hx⟩ := intermediate_value_Icc h cf.continuousOn e
    exact ⟨x,hx⟩
  refine ⟨mf.orderIsoOfSurjective F surj,ft,?_⟩
  intro x hx
  have h := df x
  rw [show p x = x by simp [p,max_eq_right hx.1,min_eq_right hx.2]] at h
  exact h

theorem mirror_arclength {B : Space → Space} {line : ℝ → Space} {W : ℝ → ℝ} {l r h : ℝ}
    (lr : l < r) (cw : ContinuousOn W (Icc l r)) (pos : ∀ t ∈ Icc l r, 0 < W t)
    (ne : ∀ t ∈ Icc l r, B (line t) ≠ 0)
    (d : ∀ t ∈ Icc l r, HasDerivAt line (W t • bhat B (line t)) t)
    (el : ‖B (line l)‖ = h) (er : ‖B (line r)‖ = h)
    (inside : ∀ t ∈ Ioo l r, ‖B (line t)‖ < h)
    (dl : deriv (fun t => ‖B (line t)‖) l < 0) (dr : 0 < deriv (fun t => ‖B (line t)‖) r)
    {t : ℝ} (ht : t ∈ Icc l r) : RegularMirrorBirth B (line t) h := by
  obtain ⟨F,ft,df⟩ := arc_clock lr cw pos t
  have di (s : ℝ) (hs : F.symm s ∈ Icc l r) :
      HasDerivAt F.symm (W (F.symm s))⁻¹ s :=
    HasDerivAt.of_local_left_inverse F.symm.continuous.continuousAt (df _ hs)
      (pos _ hs).ne' (Eventually.of_forall F.apply_symm_apply)
  let g := fun x => ‖B (line x)‖
  have dg (x : ℝ) (hx : x ∈ Icc l r) (nz : deriv g x ≠ 0) :
      deriv (g ∘ F.symm) (F x) = deriv g x * (W x)⁻¹ := by
    have e : DifferentiableAt ℝ g (F.symm (F x)) := by
      rw [F.symm_apply_apply]
      exact differentiableAt_of_deriv_ne_zero nz
    have dd := (e.hasDerivAt.comp (F x) (di (F x) (by simpa))).deriv
    simpa using dd
  refine ⟨line ∘ F.symm,F l,F r,F.strictMono lr,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← ft]
    exact ⟨F.monotone ht.1,F.monotone ht.2⟩
  · simp [← ft]
  · intro s hs
    have mem : F.symm s ∈ Icc l r := by
      simpa using And.intro (F.symm.monotone hs.1) (F.symm.monotone hs.2)
    refine ⟨ne _ mem,?_⟩
    have h := (d _ mem).scomp s (di s mem)
    rw [inv_smul_smul₀ (pos _ mem).ne'] at h
    exact h
  · simpa using el
  · simpa using er
  · intro s hs
    exact inside _ (by simpa using And.intro (F.symm.strictMono hs.1) (F.symm.strictMono hs.2))
  · change deriv (g ∘ F.symm) (F l) < 0
    have hl := left_mem_Icc.mpr lr.le
    rw [dg l hl dl.ne]
    exact mul_neg_of_neg_of_pos dl (inv_pos.mpr (pos _ hl))
  · change 0 < deriv (g ∘ F.symm) (F r)
    have hr := right_mem_Icc.mpr lr.le
    rw [dg r hr dr.ne']
    exact mul_pos dr (inv_pos.mpr (pos _ hr))

end PlasmaLean.Circular
