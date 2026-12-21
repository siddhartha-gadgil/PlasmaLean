/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerCompact

/-! # Real analyticity of lifts with constant increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology

theorem analytic_slice (ana : ∀ {s A : ℝ} {f : Angular},
    0 < s → 0 ≤ A → StripFunction s A f → AnalyticOnNhd ℂ f (strip s))
    {s : ℝ} {g : Angular} (hs : 0 < s) (hol : ∀ z ∈ strip s, DifferentiableAt ℂ g z)
    (pa : ∀ x y : ℂ, (x,y) ∈ strip s →
      g (x+2*π,y) - g (x,y) = g (2*π,0) - g (0,0))
    (pu : ∀ x y : ℂ, (x,y) ∈ strip s →
      g (x,y+2*π) - g (x,y) = g (0,2*π) - g (0,0)) :
    AnalyticOnNhd ℝ (slice g) univ := by
  let a := (g (2*π,0) - g (0,0)) / (2*π)
  let b := (g (0,2*π) - g (0,0)) / (2*π)
  let L : Angles →L[ℂ] ℂ := a • ContinuousLinearMap.fst ℂ ℂ ℂ +
    b • ContinuousLinearMap.snd ℂ ℂ ℂ
  let f := (strip s).indicator (fun z => g z - L z)
  have eq (z : Angles) (hz : z ∈ strip s) :
      f =ᶠ[𝓝 z] fun w => g w - L w := by
    filter_upwards [(strip_open s).mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  have df (z : Angles) (hz : z ∈ strip s) : DifferentiableAt ℂ f z :=
    ((hol z hz).sub L.differentiableAt).congr_of_eventuallyEq (eq z hz)
  have nz : (2*(π:ℂ)) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  have fa (x y : ℂ) : f (x+2*π,y) = f (x,y) := by
    have e : (x+2*π,y) ∈ strip s ↔ (x,y) ∈ strip s := by simp [strip]
    by_cases h : (x,y) ∈ strip s
    · rw [(eq _ (e.mpr h)).eq_of_nhds, (eq _ h).eq_of_nhds]
      change g _ - (a*(x+2*π)+b*y) = g _ - (a*x+b*y)
      have ha : a*(2*π) = g (2*π,0) - g (0,0) := div_mul_cancel₀ _ nz
      linear_combination pa x y h - ha
    · exact (indicator_of_notMem (mt e.mp h) _).trans (indicator_of_notMem h _).symm
  have fu (x y : ℂ) : f (x,y+2*π) = f (x,y) := by
    have e : (x,y+2*π) ∈ strip s ↔ (x,y) ∈ strip s := by simp [strip]
    by_cases h : (x,y) ∈ strip s
    · rw [(eq _ (e.mpr h)).eq_of_nhds, (eq _ h).eq_of_nhds]
      change g _ - (a*x+b*(y+2*π)) = g _ - (a*x+b*y)
      have hb : b*(2*π) = g (0,2*π) - g (0,0) := div_mul_cancel₀ _ nz
      linear_combination pu x y h - hb
    · exact (indicator_of_notMem (mt e.mp h) _).trans (indicator_of_notMem h _).symm
  obtain ⟨A,nn,bound⟩ := bounded_periodic hs df fa fu
  intro z _
  have emb : AnalyticAt ℝ embedPoint z :=
    ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).prod
      ((Complex.ofRealCLM.analyticAt _).comp analyticAt_snd)
  have h := ana (half_pos hs) nn bound (embedPoint z) (by simp [strip,embedPoint,half_pos hs])
  have hg : AnalyticAt ℂ g (embedPoint z) := by
    apply (h.add (L.analyticAt _)).congr
    filter_upwards [eq (embedPoint z) (by simp [strip,embedPoint,hs])] with w hw
    simp [hw]
  exact (Complex.reCLM.analyticAt _).comp ((hg.restrictScalars (𝕜 := ℝ)).comp emb)

end PlasmaLean.Circular.CoilControl.Newton
