/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeBound

/-! # Local boundedness at a regular face -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift

open Set Fields Filter Topology Metric MeasureTheory
open CoilControl.Newtonian Forms Fields.QSRank

namespace Cone


variable {U : Set Space} {x : Space} {f : Space → ℝ}

/-- A local defining function, with either convention for including the face. -/
def Side (U : Set Space) (x : Space) :=
  ∃ d : Space → ℝ, ContDiffAt ℝ 1 d x ∧ (∃ w, ‖w‖ < 1 ∧ 0 < fderiv ℝ d x w) ∧
    ∀ᶠ y in 𝓝 x, (y ∈ U → 0 ≤ d y) ∧ (0 < d y → y ∈ U)

theorem Side.local_bound {K : Set Space} (side : Side U x)
    (cp : IsCompact K) (inc : U ⊆ K) (mu : MeasurableSet U) (hf : WindowH U 2 f) :
    ∃ S ∈ 𝓝 x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂volume.restrict U, y ∈ S → ‖f y‖ ≤ C := by
  obtain ⟨d,cd,⟨w,pw,dw⟩,si⟩ := side
  have a : ContinuousAt (fun p : Space × Space => fderiv ℝ d p.1 p.2) (x,w) :=
    ((cd.continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply continuousAt_snd
  obtain ⟨δ,pδ,good⟩ := Metric.mem_nhds_iff.mp (a.eventually (lt_mem_nhds dw))
  obtain ⟨ε,pε,sd⟩ := Metric.mem_nhds_iff.mp (si.and (cd.eventually (by simp)))
  let r := min δ (1-‖w‖) / 2
  have pr : 0 < r := half_pos (lt_min pδ (sub_pos.mpr pw))
  let b : ContDiffBump w := ⟨r/2,r,half_pos pr,half_lt_self pr⟩
  have sm (z : Space) (hz : z ∈ tsupport (⇑b)) : dist z w < δ ∧ ‖z‖ < 1 := by
    rw [b.tsupport_eq,mem_closedBall] at hz
    change dist z w ≤ min δ (1-‖w‖) / 2 at hz
    have h := norm_sub_norm_le z w
    rw [← dist_eq_norm] at h
    constructor <;> linarith [min_le_left δ (1-‖w‖),min_le_right δ (1-‖w‖)]
  let R := min 1 (min ε δ / 3)
  have pR : 0 < R := lt_min zero_lt_one (by positivity)
  have off (z : Space) (h : 1 ≤ ‖z‖) : b z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun m => (sm z m).2.not_ge h)
  refine ⟨ball x R,ball_mem_nhds _ pR,window_bound cp inc mu hf
    (b.contDiff (n := 2)) b.hasCompactSupport off b.integral_pos pR (S := ball x R ∩ U) ?_ |>.imp ?_⟩
  rotate_left
  · intro C a
    refine ⟨a.1,?_⟩
    filter_upwards [a.2,ae_restrict_mem mu] with y hy m h using hy ⟨h,m⟩
  intro y hy t pt ht z hz
  let F := fun s : ℝ => d (y+s • z)
  have hh (s : ℝ) (hs : s ∈ Icc 0 (t^2)) : dist (y+s • z) x < min ε δ := by
    have t1 := ht.trans (min_le_left _ _)
    have b1 := hs.2.trans (show t^2 ≤ R by nlinarith)
    have b2 := mul_le_of_le_one_right hs.1 (sm z hz).2.le
    apply (dist_triangle _ y _).trans_lt
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.1]
    have y1 := mem_ball.mp hy.1
    have b3 : R ≤ min ε δ / 3 := min_le_right _ _
    linarith
  have der (s) (hs : s ∈ Icc 0 (t^2)) : HasDerivAt F (fderiv ℝ d (y+s • z) z) s := by
    have c : ContDiffAt ℝ 1 d (y+s • z) := (sd (mem_ball.mpr (lt_min_iff.mp (hh s hs)).1)).2
    have g : HasDerivAt (fun a : ℝ => y+a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add y
    exact (c.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s g
  have mono : StrictMonoOn F (Icc 0 (t^2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    intro s hs
    rw [(der s (interior_subset hs)).deriv]
    exact good (show (y+s • z,z) ∈ ball (x,w) δ by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt (lt_min_iff.mp (hh s (interior_subset hs))).2 (sm z hz).1)
  have u := left_mem_Icc.mpr (sq_nonneg t)
  have v := right_mem_Icc.mpr (sq_nonneg t)
  have base : 0 ≤ F 0 := by
    have a := (sd (mem_ball.mpr (lt_min_iff.mp (hh 0 u)).1)).1
    exact a.1 (by simpa using hy.2)
  exact (sd (mem_ball.mpr (lt_min_iff.mp (hh _ v)).1)).1.2 (base.trans_lt (mono u v (by positivity)))

end Cone
end PlasmaLean.Circular.Construction.Flow.Persist.AmbientShift
