/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationTrial


/-! # Real defect of a trial graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

theorem Trial.real_defect {P : Angles → Angles} {X : ℂ → Angles} {q : Angles → ℂ}
    {τ s r M w e : ℝ} {E : Plane → Plane} (g : InvariantGraph τ s r E)
    (h : CircleInput τ s r E)
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 →
      P (embedPoint x) = embedPoint (twistStep τ s E x))
    (x : Trial P X q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M w (1/4) e)
    (pw : 0 < w) (t : ℝ) :
    ‖embedPoint (twistStep τ s E ((X t).1.re,(X t).2.re)) - X (t + (shift τ s r : ℂ))‖ ≤
      divisorScale τ s * e / (2*M^4) := by
  have bnd := (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans ((x.near pw).1 t))
  simp only [Prod.snd_sub,embedPoint,Complex.ofReal_re,Complex.sub_re] at bnd
  have act : r + g.V t ∈ Icc (3/2:ℝ) (9/2) := g.action h.2.2.1 t
  have inside : (X t).2.re ∈ Icc (1:ℝ) 5 := by
    constructor <;> linarith [act.1,act.2,(abs_le.mp bnd).1,(abs_le.mp bnd).2]
  rw [← agree _ inside, ← (x.real t).embed]
  exact x.small t (by simpa using pw)

end PlasmaLean.Circular.Construction.Flow.RotationSeries
