/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationTrial

/-! # One step of the iteration with a reserved margin in the graph estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {H I : ℝ → ℝ}
  {τ s r M K J R N b σ e a d : ℝ}

theorem Scheme.step (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0)
    (h : Scheme P q H I (shift τ s r) (divisorScale τ s) M K J R N b σ e a d)
    (n : ℕ) (X : ℂ → Angles)
    (x : Trial P X q H I (shift τ s r) (divisorScale τ s) M
      (width b σ n) (d-cut a n) (targetError e n)) :
    ∃ Y : ℂ → Angles, Trial P Y q H I (shift τ s r) (divisorScale τ s) M
      (width b σ (n+1)) (d-cut a (n+1)) (targetError e (n+1)) ∧
      ∀ z : ℂ, |z.im| < b → ‖Y z-X z‖ ≤ cut a n/2 := by
  have p := cut_pos h.ps n
  have u := (cut_le h.ps n).trans h.unit
  have pa := cut_pos h.pa n
  have ca := cut_le h.pa n
  have pe := target_nonneg h.pe n
  have pg : 0 < divisorScale τ s := by unfold divisorScale; positivity
  have low : b ≤ width b σ n := by unfold width; linarith
  have upper : width b σ n ≤ b+6*σ := by unfold width; linarith [cut_le h.ps n]
  obtain ⟨data,re⟩ := h.uniform X _ _ low upper pe (x.weaken (sub_le_self _ pa.le))
  have mv := schedule_radius h.ps h.pa.le h.move n
  have step : stepRadius M K (targetError e n) (cut σ n) ≤ cut a n/2 :=
    ((div_le_iff₀ p).mp mv).trans (mul_le_of_le_one_right (by positivity) u)
  have lt : 3*cut σ n < width b σ n := by unfold width; linarith [h.pb]
  obtain ⟨Y,c,_,bd⟩ := data.improve hf ht hs re h.ref (x.near (h.pb.trans_le low)) pe p u lt
    (by linarith [h.radius]) (by linarith [h.margin])
  rw [width_next, cut_succ a n]
  refine ⟨Y,⟨fun z hz => c.hol z (by linarith),c.real,c.periods,?_,?_,?_⟩,
    fun z hz => (c.move z (by unfold width; linarith)).trans step⟩
  · intro z hz
    refine (norm_sub_le_norm_sub_add_norm_sub _ (X z) _).trans ?_
    linarith [c.move z (by linarith),x.close z (by linarith)]
  · intro z hz
    refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv X z) _).trans ?_
    linarith [c.slope x.hol p hz,x.slope z (by linarith)]
  · intro z hz
    exact (bd z hz).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (schedule_error h.ps h.pe h.err n) pg.le) (by positivity))

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
