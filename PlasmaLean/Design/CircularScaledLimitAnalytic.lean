/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerAnalytic
public import PlasmaLean.Design.CircularPowerPeriodic

/-! # Complex analyticity for labels with constant angular increments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Real Topology

private theorem periodic_analytic {s : ℝ} {f : Angular}
    (hol : ∀ z ∈ strip s, DifferentiableAt ℂ f z)
    (pa : ∀ x y : ℂ, f (x+2*π,y) = f (x,y))
    (pu : ∀ x y : ℂ, f (x,y+2*π) = f (x,y)) :
    AnalyticOnNhd ℂ f (strip s) := by
  intro z hz
  let r := s - max |z.1.im| |z.2.im|
  have pr : 0 < r := sub_pos.mpr (max_lt hz.1 hz.2)
  let F : Angular := fun w => f (w+z)
  have df (w : Angles) (hw : w ∈ strip r) : DifferentiableAt ℂ F w := by
    have sub : w+z ∈ strip s := by
      have l := le_max_left |z.1.im| |z.2.im|
      have u := le_max_right |z.1.im| |z.2.im|
      change |w.1.im| < s - _ ∧ |w.2.im| < s - _ at hw
      simp only [strip,mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Complex.add_im]
      constructor <;> exact (abs_add_le _ _).trans_lt (by linarith [hw.1,hw.2])
    exact (hol _ sub).comp w (f := fun w => w+z) (by fun_prop)
  obtain ⟨a,b⟩ := z
  obtain ⟨A,nn,h⟩ := bounded_periodic pr df
    (fun x y => by simp [F,Prod.mk_add_mk,add_right_comm x (2*(π:ℂ)) _,pa])
    (fun x y => by simp [F,Prod.mk_add_mk,add_right_comm y (2*(π:ℂ)) _,pu])
  have t : AnalyticAt ℂ F ((a,b)-(a,b)) :=
    strip_analytic (half_pos pr) nn h _ (by simp [strip,half_pos pr])
  have d : AnalyticAt ℂ (fun w : Angles => w-(a,b)) (a,b) := analyticAt_id.sub analyticAt_const
  simpa [F,Function.comp_def] using t.comp (f := fun w => w-(a,b)) d

theorem increments_analytic {s : ℝ} {g : Angular} (_hs : 0 < s)
    (hol : ∀ z ∈ strip s, DifferentiableAt ℂ g z)
    (pa : ∀ x y : ℂ, (x,y) ∈ strip s → g (x+2*π,y) - g (x,y) = g (2*π,0) - g (0,0))
    (pu : ∀ x y : ℂ, (x,y) ∈ strip s → g (x,y+2*π) - g (x,y) = g (0,2*π) - g (0,0)) :
    AnalyticOnNhd ℂ g (strip s) := by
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
  intro z hz
  have h := periodic_analytic df fa fu z hz
  apply (h.add (L.analyticAt _)).congr
  filter_upwards [eq z hz] with w hw
  simp [hw]

end PlasmaLean.Circular.CoilControl.Newton
