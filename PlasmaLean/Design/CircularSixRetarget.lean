/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixSolve
public import PlasmaLean.Design.CircularPersistPrepared

/-! # Changing the target rotation of an exact trial curve -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries

open Set Real Persist PlasmaLean.Circular.CoilControl.Newton

variable {P : Angles → Angles} {Y : ℂ → Angles} {q : Angles → ℂ}
    {H I : ℝ → ℝ} {Ω γ M w d A : ℝ}

theorem Trial.retarget (x : Trial P Y q H I Ω γ M w d 0) (pg : 0 < γ) (hm : 1 ≤ M)
    (bd : ∀ z : ℂ, |z.im| < w → ‖deriv Y z‖ ≤ A) (ω : ℝ) :
    Trial P Y q H I ω γ M w d (2*M^4*A/γ * |ω-Ω|) := by
  refine { x with small := ?_ }
  have diff : DifferentiableOn ℂ Y {z : ℂ | |z.im| < w} :=
    fun z hz => (x.hol z hz).differentiableWithinAt
  have an (z : ℂ) (hz : |z.im| < w) : AnalyticAt ℂ Y z ∧ ‖deriv Y z‖ ≤ A :=
    ⟨diff.analyticAt ((isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hz),
      bd z hz⟩
  have eq (z : ℂ) (hz : |z.im| < w) : P (Y z) = Y (z+Ω) := by
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa [residual] using x.small z hz)
  intro z hz
  apply (residual_bound an eq ω z hz).trans_eq
  have pm : 0 < M := by linarith
  field_simp

theorem Trial.uniform_slope (ah : AnalyticOnNhd ℝ H univ) (ai : AnalyticOnNhd ℝ I univ)
    (ph : ∀ t, H (t+2*π) = H t+2*π) (pi : Function.Periodic I (2*π)) :
    ∃ A : ℝ, 0 < A ∧ ∀ {P Y q Ω γ M w d e}, Trial P Y q H I Ω γ M w d e → d ≤ 1 →
      ∀ z : ℂ, |z.im| < w → ‖deriv Y z‖ ≤ A := by
  have ah' : AnalyticOnNhd ℝ (fun t => H t - t) univ :=
    fun t ht => (ah t ht).sub analyticAt_id
  obtain ⟨N,hn⟩ := height_bound ah' (by intro t; simp [ph])
  obtain ⟨L,hl⟩ := height_bound ai pi
  have pn := (abs_nonneg _).trans (hn 0)
  have pl := (abs_nonneg _).trans (hl 0)
  refine ⟨2+N+L,by positivity,?_⟩
  intro P Y q Ω γ M w d e x hd z hz
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add ((x.slope z hz).trans hd) (le_refl _)).trans ?_)
  simp only [embedPoint,Prod.norm_def,Complex.norm_real,Real.norm_eq_abs]
  have bh : |deriv (H - fun t => t) z.re| ≤ N := hn z.re
  rw [((ah z.re (mem_univ _)).differentiableAt.hasDerivAt.sub (hasDerivAt_id' _)).deriv] at bh
  rw [add_comm,← le_sub_iff_add_le]
  refine max_le (abs_le.mpr ?_) (by linarith [hl z.re])
  constructor <;> linarith [(abs_le.mp bh).1,(abs_le.mp bh).2]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
