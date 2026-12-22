/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpStackAngle

/-! # Joint pressure and angle continuity of the limiting label derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton.Setup
open Set Filter Topology Metric

private theorem local_bound {ρ B : ℝ} {f : ℂ → ℂ} {c : ℂ}
    (hol : DifferentiableOn ℂ f (ball 0 ρ))
    (bd : ∀ t ∈ ball (0:ℂ) ρ, ‖f t-c‖ ≤ B)
    {x y : ℂ} (px : ‖x‖ < ρ) (hy : ‖y-x‖ < (ρ-‖x‖)/2) :
    ‖f y - f x‖ ≤ (2*B/(ρ-‖x‖))*‖y-x‖ := by
  have mem (z : ℂ) (hz : z ∈ ball (0:ℂ) (ρ-‖x‖)) : z+x ∈ ball (0:ℂ) ρ :=
    mem_ball_zero_iff.mpr ((norm_add_le z x).trans_lt (lt_sub_iff_add_lt.mp
      (mem_ball_zero_iff.mp hz)))
  have h : DifferentiableOn ℂ (fun z => f (z+x)-c) (ball 0 (ρ-‖x‖)) :=
    fun z hz => (((hol.differentiableAt (isOpen_ball.mem_nhds (mem z hz))).comp z
      (differentiableAt_id.add_const x)).sub_const c).differentiableWithinAt
  simpa using small_disc (sub_pos.mpr px) h (fun z hz => bd _ (mem z hz)) hy

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}

private theorem mem_disc {t : ℝ} (ht : |t| < q.ρ) : (t:ℂ) ∈ ball (0:ℂ) q.ρ := by
  simpa [mem_ball_zero_iff,Real.norm_eq_abs] using ht

private theorem Sequence.joint_stage (h : u.Sequence w G) (fix : ∀ t, u.seed t = u.seed 0)
    (i : ℕ) (p : ℝ × (ℝ × ℝ)) (hp : |p.1| < q.ρ) :
    ContinuousAt (fun v : ℝ × (ℝ × ℝ) => fderiv ℝ (slice (G i v.1).X) v.2) p := by
  let F := fun (t : ℝ) => fderiv ℝ (slice (G i t).X)
  have pos : 0 < q.run.width i := (w.atStep i).pos
  have sm := (h.st i).smooth
  have c : Continuous (F p.1) := (contDiff_one_iff_fderiv.mp
    (slice_smooth pos (sm.smooth _ (mem_disc hp)).x)).2
  have bound (y : ℝ) (hy : |y| < q.ρ) (yl : |y-p.1| < (q.ρ-|p.1|)/2)
      (z : ℝ × ℝ) :
      dist (F y z) (F p.1 z) ≤ 2*((2*q.spent i/(q.ρ-|p.1|))*|y-p.1|) := by
    let a : Angles := (z.1,z.2)
    have ha : a ∈ strip (q.run.width i) := by simp [strip,a,pos]
    have n := (h.st i).near
    let f := fun t : ℂ => (G i t).state a
    have val : DifferentiableOn ℂ f (ball 0 q.ρ) := sm.values _ ha
    have bd (t : ℂ) (ht : t ∈ ball (0:ℂ) q.ρ) := n t ht a ha
    simp only [fix,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] at bd
    have b1 := local_bound val.snd.snd.fst (fun t ht => (bd t ht).2.2.1)
      (mem_ball_zero_iff.mp (mem_disc hp)) (y := y)
      (by simpa [← Complex.ofReal_sub,Real.norm_eq_abs] using yl)
    have b2 := local_bound val.snd.fst (fun t ht => (bd t ht).2.1)
      (mem_ball_zero_iff.mp (mem_disc hp)) (y := y)
      (by simpa [← Complex.ofReal_sub,Real.norm_eq_abs] using yl)
    simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at b1 b2
    rw [dist_eq_norm]
    exact slice_deriv_bound pos (sm.smooth _ (mem_disc hy)).x
      (sm.smooth _ (mem_disc hp)).x z b1 b2
  have t : Tendsto (fun v : ℝ × (ℝ × ℝ) => |v.1-p.1|) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_fst.continuousAt (x := p)).tendsto.sub_const p.1 |>.abs
  have l := ((t.const_mul (2*q.spent i/(q.ρ-|p.1|))).const_mul 2)
  simp only [mul_zero] at l
  have d : Tendsto (fun v : ℝ × (ℝ × ℝ) => dist (F v.1 v.2) (F p.1 v.2)) (𝓝 p) (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ l
    filter_upwards [(continuous_fst.abs.continuousAt (x := p)).eventually (gt_mem_nhds hp),
      t.eventually (gt_mem_nhds (half_pos (sub_pos.mpr hp)))] with v hv hl
    exact bound v.1 hv hl v.2
  have l' : Tendsto (fun v : ℝ × (ℝ × ℝ) => F p.1 v.2) (𝓝 p) (𝓝 (F p.1 p.2)) :=
    c.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto
  exact l'.congr_dist (by simpa [dist_comm] using d)

theorem Sequence.joint_x (h : u.Sequence w G) (fix : ∀ t, u.seed t = u.seed 0) :
    ∃ X : ℝ → Label, (∀ t : ℝ, |t| < q.ρ → ∀ z, Tendsto (fun i => slice (G i t).X z)
      atTop (𝓝 (X t z))) ∧ ∀ p : ℝ × (ℝ × ℝ), |p.1| < q.ρ →
        ContinuousAt (fun v : ℝ × (ℝ × ℝ) => fderiv ℝ (X v.1) v.2) p := by
  have c (t : ℝ) (ht : |t| < q.ρ) := (corrections h.st h.up (mem_disc ht)).1
  choose! X lim using fun t ht => (c t ht).limit
  let S := {p : ℝ × (ℝ × ℝ) | |p.1| < q.ρ}
  let F := fun i (p : ℝ × (ℝ × ℝ)) => fderiv ℝ (slice (G i p.1).X) p.2
  obtain ⟨D,td,_⟩ := uniform_steps (f := F) (s := S) q.run.budget.summable
    (fun i p hp => (c p.1 hp).step i p.2)
  have cd : ContinuousOn D S := td.continuousOn (Eventually.of_forall fun i p hp =>
    (h.joint_stage fix i p hp).continuousWithinAt).frequently
  have eq : EqOn (fun v : ℝ × (ℝ × ℝ) => fderiv ℝ (X v.1) v.2) D S := by
    intro v hv
    apply ContinuousLinearMap.ext
    intro y
    exact tendsto_nhds_unique ((lim v.1 hv).1.slope v.2 y)
      ((ContinuousLinearMap.apply ℝ ℝ y).continuous.continuousAt.tendsto.comp (td.tendsto_at hv))
  refine ⟨X,fun t ht => (lim t ht).1.point,fun p hp =>
    (cd.congr eq).continuousAt ?_⟩
  exact (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hp

end PlasmaLean.Circular.CoilControl.Newton.Setup
