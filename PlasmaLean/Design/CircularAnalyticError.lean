/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmallTwist

/-! # Analyticity of the rescaled twist error and its translates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control

theorem analytic_error {τ s : ℝ} {E : Plane → Plane} {x : Plane} (hs : s ≠ 0)
    (h : AnalyticAt ℝ (twistStep τ s E) x) : AnalyticAt ℝ E x := by
  let T := twistStep τ s E
  have a : AnalyticAt ℝ (fun y => ((T y).1 - (y.1 + omega*(2*π)))/s^2 - τ*y.2) x :=
    ((analyticAt_fst.comp h).sub (analyticAt_fst.add analyticAt_const)).div_const.sub
      (analyticAt_const.mul analyticAt_snd)
  have b : AnalyticAt ℝ (fun y => ((T y).2 - y.2)/s^2) x :=
    ((analyticAt_snd.comp h).sub analyticAt_snd).div_const
  convert a.prod b using 1
  funext y
  simp [T,twistStep,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]

theorem analytic_period {E : Plane → Plane}
    (per : ∀ x : Plane, E (x.1+2*π,x.2) = E x) {x : Plane} (hx : AnalyticAt ℝ E x)
    (n : ℤ) : AnalyticAt ℝ E (x.1 + n • (2*π), x.2) := by
  let G := fun y : Plane => (y.1 - n • (2*π),y.2)
  have ag : AnalyticAt ℝ G (x.1 + n • (2*π),x.2) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have eq : E ∘ G = E := by
    funext y
    have p : Function.Periodic (fun t => E (t,y.2)) (2*π) := fun t => per (t,y.2)
    exact p.sub_zsmul_eq (x := y.1) n
  rw [← eq]
  exact hx.comp_of_eq ag (by simp [G])

end PlasmaLean.Circular.Construction.Flow
