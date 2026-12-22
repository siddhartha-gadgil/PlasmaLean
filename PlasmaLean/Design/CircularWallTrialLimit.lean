/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSchedule
public import PlasmaLean.Design.CircularWallTrial

/-! # The limit of pinned translated trials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Real Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton


private theorem pair_limit {v : ℕ → Angles} {w : Angles} (l : Tendsto v atTop (𝓝 w))
    (h : ∀ n, RealPair (v n)) : RealPair w := by
  have r₁ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp l)
  have r₂ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp l)
  exact ⟨tendsto_nhds_unique r₁ (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (h n).1.symm)),
    tendsto_nhds_unique r₂ (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (h n).2.symm))⟩

theorem wall_trial_limit {P : Angles → Angles} {Z : ℂ → Angles} {Y : ℕ → ℂ → Angles}
    {v : ℕ → Angles} {Ω b σ a d e : ℝ}
    (pb : 0 < b) (ps : 0 < σ) (pa : 0 < a)
    (T : ∀ n, WallTrial P Z (Y n) (v n) Ω (width b σ n) (d-cut a n) (wallErr e n))
    (steps : ∀ n, ‖v (n+1)-v n‖ ≤ cut a n/2 ∧
      ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z - Y n z‖ ≤ cut a n/2)
    {R : ℝ} (pr : 0 < R)
    (cont : ∀ n, ∀ z : ℂ, |z.im| < b → ∀ x ∈ closedBall (Y n z) R, ContinuousAt P x) :
    ∃ X w, WallTrial P Z X w Ω b d 0 := by
  have low (n : ℕ) : b ≤ width b σ n := by unfold width; linarith [cut_pos ps n]
  have W (n : ℕ) := (T n).weaken (sub_le_self d (cut_pos pa n).le)
  have su : Summable (fun n => cut a n/2) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left a).div_const 2
  have sv : Summable (fun n => dist (v n) (v (n+1))) := by
    apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ su
    intro n
    rw [dist_comm,dist_eq_norm]
    exact (steps n).1
  obtain ⟨w,lw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist sv)
  obtain ⟨U,lim⟩ := strip_limit su
    (fun n z hz => (T n).hol z (hz.trans_le (low n))) (fun n => (steps n).2)
  let X := fun z : ℂ => if |z.im| < b then U z else Y 0 z
  have L (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ X z ∧
      Tendsto (fun n => Y n z) atTop (𝓝 (X z)) ∧
      Tendsto (fun n => deriv (Y n) z) atTop (𝓝 (deriv X z)) := by
    have eq : X =ᶠ[𝓝 z] U := (Complex.continuous_im.abs.continuousAt.eventually
      (gt_mem_nhds hz)).mono fun _ h => ite_eq_left h
    rw [eq.deriv_eq,eq.self_of_nhds]
    exact ⟨(lim z hz).1.congr_of_eventuallyEq eq,(lim z hz).2⟩
  refine ⟨X,w,?_,fun z hz => (L z hz).1,?_,⟨?_,(T 0).periods.ret,(T 0).periods.density⟩,
    pair_limit lw (fun n => (T n).vr),?_,?_,?_,?_⟩
  · exact tendsto_nhds_unique (L 0 (by simpa using pb)).2.1
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (T n).pin.symm))
  · intro t
    exact pair_limit (L t (by simp [pb])).2.1 (fun n => (T n).real t)
  · intro z
    by_cases hz : |z.im| < b
    · exact tendsto_nhds_unique (L (z+2*π) (by simpa using hz)).2.1
        (((L z hz).2.1.add_const _).congr' (Eventually.of_forall fun n =>
          ((T n).periods.curve z).symm))
    · simpa [X,hz] using (T 0).periods.curve z
  · exact le_of_tendsto lw.norm (Eventually.of_forall fun n => (W n).size)
  · intro z hz
    exact le_of_tendsto ((L z hz).2.1.sub_const _).norm
      (Eventually.of_forall fun n => (W n).near z (hz.trans_le (low n)))
  · intro z hz
    exact le_of_tendsto ((L z hz).2.2.sub_const _).norm
      (Eventually.of_forall fun n => (W n).slope z (hz.trans_le (low n)))
  · intro z hz
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (L z hz).2.1 R pr).exists
    have cp := cont n z hz (X z) (by rw [mem_closedBall,dist_comm]; exact hn.le)
    have left := (cp.tendsto.comp (L z hz).2.1).add lw
    have right := (L (z+Ω) (by simpa using hz)).2.1
    exact le_of_tendsto_of_tendsto (left.sub right).norm (wallErr_tendsto e)
      (Eventually.of_forall fun n => (T n).small z (hz.trans_le (low n)))

end PlasmaLean.Circular.Construction.Flow.RotationSeries
