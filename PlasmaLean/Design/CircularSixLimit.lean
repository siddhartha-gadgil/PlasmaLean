/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixSchedule
public import PlasmaLean.Design.CircularIterationConverge

/-! # Passage to the analytic limit under sixth-power divisor estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Real Filter Topology Metric PlasmaLean.Circular.CoilControl.Newton

theorem six_limit {P : Angles → Angles} {q : Angles → ℂ} {Y : ℕ → ℂ → Angles}
    {H I : ℝ → ℝ} {Ω γ M b σ a d e : ℝ}
    (pb : 0 < b) (ps : 0 < σ) (pa : 0 < a) (_pg : 0 < γ) (_hm : 1 ≤ M)
    (T : ∀ n, Trial P (Y n) q H I Ω γ M (width b σ n) (d-cut a n) (sixError e n))
    (steps : ∀ n, ∀ z : ℂ, |z.im| < b → ‖Y (n+1) z - Y n z‖ ≤ cut a n/2)
    {R : ℝ} (pr : 0 < R)
    (cont : ∀ n, ∀ z : ℂ, |z.im| < b → ∀ x ∈ closedBall (Y n z) R, ContinuousAt P x) :
    ∃ X, Trial P X q H I Ω γ M b d 0 ∧ ∀ z : ℂ, |z.im| < b →
      P (X z) = X (z+Ω) ∧ Tendsto (fun n => Y n z) atTop (𝓝 (X z)) ∧
      Tendsto (fun n => deriv (Y n) z) atTop (𝓝 (deriv X z)) := by
  have low (n : ℕ) : b ≤ width b σ n := by unfold width; linarith [cut_pos ps n]
  have W (n : ℕ) := (T n).weaken (sub_le_self d (cut_pos pa n).le)
  have su : Summable (fun n => cut a n/2) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left a).div_const 2
  obtain ⟨Z,lim⟩ := strip_limit su
    (fun n z hz => (T n).hol z (hz.trans_le (low n))) steps
  let X := fun z : ℂ => if |z.im| < b then Z z else Y 0 z
  have L (z : ℂ) (hz : |z.im| < b) : DifferentiableAt ℂ X z ∧
      Tendsto (fun n => Y n z) atTop (𝓝 (X z)) ∧
      Tendsto (fun n => deriv (Y n) z) atTop (𝓝 (deriv X z)) := by
    have eq : X =ᶠ[𝓝 z] Z := (Complex.continuous_im.abs.continuousAt.eventually
      (gt_mem_nhds hz)).mono fun _ h => ite_eq_left h
    rw [eq.deriv_eq,eq.self_of_nhds]
    exact ⟨(lim z hz).1.congr_of_eventuallyEq eq,(lim z hz).2⟩
  have close (z : ℂ) (hz : |z.im| < b) : ‖X z - embedPoint (H z.re,I z.re)‖ ≤ d :=
    le_of_tendsto (((L z hz).2.1).sub_const _).norm
      (Eventually.of_forall fun n => (W n).close z (hz.trans_le (low n)))
  have sol (z : ℂ) (hz : |z.im| < b) : P (X z) = X (z+Ω) := by
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (L z hz).2.1 R pr).exists
    have cp := cont n z hz (X z) (by rw [mem_closedBall,dist_comm]; exact hn.le)
    have left := cp.tendsto.comp (L z hz).2.1
    have right := (L (z+Ω) (by simpa using hz)).2.1
    have deflim : Tendsto (fun n => residual P (Y n) Ω z) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => (T n).small z (hz.trans_le (low n)))
      simpa only [mul_zero,zero_div] using ((sixError_tendsto e).const_mul γ).div_const (2*M^4)
    exact sub_eq_zero.mp (tendsto_nhds_unique (left.sub right) deflim)
  refine ⟨X,⟨fun z hz => (L z hz).1,?_,⟨?_,(T 0).periods.ret,(T 0).periods.density⟩,
    close,?_,?_⟩,fun z hz => ⟨sol z hz,(L z hz).2⟩⟩
  · intro t
    have l := (L t (by simp [pb])).2.1
    have r₁ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp l)
    have r₂ := Complex.continuous_im.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp l)
    exact ⟨tendsto_nhds_unique r₁ (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((T n).real t).1.symm)),
      tendsto_nhds_unique r₂ (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((T n).real t).2.symm))⟩
  · intro z
    by_cases hz : |z.im| < b
    · exact tendsto_nhds_unique (L (z+2*π) (by simpa using hz)).2.1
        (((L z hz).2.1.add_const _).congr' (Eventually.of_forall fun n =>
          ((T n).periods.curve z).symm))
    · simpa [X,hz] using (T 0).periods.curve z
  · intro z hz
    exact le_of_tendsto ((L z hz).2.2.sub_const _).norm
      (Eventually.of_forall fun n => (W n).slope z (hz.trans_le (low n)))
  · intro z hz
    simp [residual,sol z hz]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
