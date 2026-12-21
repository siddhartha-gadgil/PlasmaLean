/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularFrameReference


/-! # Analytic invariant circle from the limiting graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

open Set

open CircleEquation

theorem analytic_circle_of_limit {τ s r : ℝ} {E : Plane → Plane} {H I : ℝ → ℝ}
    {Y : ℂ → Angles} (lo : ∀ t, 1/2 ≤ deriv H t) (act : ∀ t, |I t-r| ≤ 1/2)
    (near : CloseGraph Y H I (1/4)) (an : ∀ t : ℝ, AnalyticAt ℂ Y t)
    (real : ∀ t : ℝ, RealPair (Y t))
    (per : ∀ t : ℝ, Y (t+2*π) = Y t + ((2*π,0) : Angles))
    (eq : ∀ t : ℝ, embedPoint (twistStep τ s E ((Y t).1.re,(Y t).2.re)) =
      Y (t + (shift τ s r : ℂ))) : AnalyticCircle τ s r E := by
  let h := fun t : ℝ => (Y t).1.re
  let i := fun t : ℝ => (Y t).2.re
  let V := fun t => i t - r
  have a (t : ℝ) : AnalyticAt ℝ (fun u : ℝ => Y u) t :=
    ((an t).restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t)
  have ah (t) : AnalyticAt ℝ h t :=
    (Complex.reCLM.analyticAt _).comp (analyticAt_fst.comp (a t))
  have ai (t) : AnalyticAt ℝ i t :=
    (Complex.reCLM.analyticAt _).comp (analyticAt_snd.comp (a t))
  have deg (t) : h (t+2*π) = h t + 2*π := by simp [h,per]
  have inc : StrictMono h := by
    apply strictMono_of_deriv_pos
    intro t
    have d : HasDerivAt (fun z => (Y z).1) (deriv Y t).1 (t:ℂ) :=
      (an t).differentiableAt.hasDerivAt.fst
    have dh : HasDerivAt h (deriv Y t).1.re t := d.real_of_complex
    have b := (Complex.abs_re_le_norm _).trans ((norm_fst_le _).trans (near.2 t))
    simp only [Prod.fst_sub,embedPoint,Complex.sub_re,Complex.ofReal_re] at b
    rw [dh.deriv]
    linarith [(abs_le.mp b).1,lo t]
  have ch := continuous_iff_continuousAt.mpr (fun t => (ah t).continuousAt)
  have ci := continuous_iff_continuousAt.mpr (fun t => (ai t).continuousAt)
  let G := (inc.orderIsoOfSurjective h (degree_one two_pi_pos ch deg)).toHomeomorph
  have vi (t) : r + V t = i t := by unfold V; ring
  refine ⟨G,V,0,inc,?_,ci.sub continuous_const,deg,?_,?_,?_⟩
  · intro t _
    simp only [vi]
    exact (ah t).prod (ai t)
  · intro t
    simp [V,i,per]
  · intro t
    have b := (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans (near.1 t))
    simp only [Prod.snd_sub,embedPoint,Complex.sub_re,Complex.ofReal_re] at b
    unfold V i
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp (act t)).1,
      (abs_le.mp (act t)).2]
  · intro t
    have e := eq t
    rw [← Complex.ofReal_add,(real (t+shift τ s r)).embed] at e
    have step : twistStep τ s E (h t,i t) = (h (t+shift τ s r),i (t+shift τ s r)) := by
      simpa [embedPoint,h,i,Prod.ext_iff] using e
    obtain ⟨x,y⟩ := Prod.mk.inj step
    change (h (t+shift τ s r) - (t+shift τ s r)) - (h t - t) =
      s^2 * (τ*V t + (E (h t,r+V t)).1) ∧
      V (t+shift τ s r) - V t = s^2 * ((E (h t,r+V t)).2 - 0)
    simp only [vi,V,shift] at x y ⊢
    constructor <;> linarith

end PlasmaLean.Circular.Construction.Flow.RotationSeries
