/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameTangent


/-! # The real trace of a small complex correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

theorem near_trace {P : Angles → Angles} {Y : ℂ → Angles} {Q : Plane → Plane}
    (hit : MeetsGraphs 1 5 Q) (Ω : ℝ) (H I : ℝ → ℝ)
    (hi : ∀ t, I t ∈ Icc (3/2:ℝ) (9/2)) {M : ℝ} (pm : 0 ≤ M)
    (low : ∀ t, 1/2 ≤ deriv H t) (up : ∀ t, |deriv I t| ≤ M)
    (hol : ∀ t : ℝ, DifferentiableAt ℂ Y t)
    (real : ∀ t : ℝ, Y t = embedPoint ((Y t).1.re,(Y t).2.re))
    (degree : ∀ t : ℝ, Y (t+2*π) = Y t + ((2*π,0) : Angles))
    (close : ∀ t : ℝ, ‖Y t - embedPoint (H t,I t)‖ ≤ 1/4)
    (slope : ∀ t : ℝ, ‖deriv Y t - embedPoint (deriv H t,deriv I t)‖ ≤ 1/4)
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x)=embedPoint (Q x)) :
    GraphTrace P Y Ω (4*M+1) := by
  let h := fun t : ℝ => (Y t).1.re
  let i := fun t : ℝ => (Y t).2.re
  have dh (t : ℝ) : HasDerivAt h (deriv Y t).1.re t := by
    have a : HasDerivAt (fun z => (Y z).1) (deriv Y t).1 (t:ℂ) := (hol t).hasDerivAt.fst
    exact a.real_of_complex
  have di (t : ℝ) : HasDerivAt i (deriv Y t).2.re t := by
    have a : HasDerivAt (fun z => (Y z).2) (deriv Y t).2 (t:ℂ) := (hol t).hasDerivAt.snd
    exact a.real_of_complex
  have coord {w : Angles} {a b : ℝ} (bd : ‖w - embedPoint (a,b)‖ ≤ 1/4) :
      |w.1.re-a| ≤ 1/4 ∧ |w.2.re-b| ≤ 1/4 := by
    have h1 := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans bd)
    have h2 := (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans bd)
    simpa [embedPoint] using And.intro h1 h2
  rw [show 4*M+1 = (M+1/4)/(1/4) by ring]
  refine graph_trace hit Ω h i (fun t => (dh t).differentiableAt)
    (fun t => (di t).differentiableAt) ?_ ?_ ?_ (by norm_num) (by positivity) ?_ ?_ real agree
  · intro t
    simp [h,degree]
  · intro t
    simp [i,degree]
  · intro t
    have b := abs_le.mp (coord (close t)).2
    unfold i
    constructor <;> linarith [(hi t).1,(hi t).2]
  · intro t
    rw [(dh t).deriv]
    linarith [(abs_le.mp (coord (slope t)).1).1,low t]
  · intro t
    rw [(di t).deriv]
    linarith [abs_sub_abs_le_abs_sub (deriv Y t).2.re (deriv I t),
      (coord (slope t)).2,up t]

end PlasmaLean.Circular.Construction.Flow.RotationSeries
