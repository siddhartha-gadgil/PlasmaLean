/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMeridianHomotopy
public import PlasmaLean.Design.CircularPathRadius

/-! # Transfer of circulation from the axis by straight segments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real Vacuum Forms Axis Construction.Flow
open scoped ContDiff Interval

def contract (f : ℝ → Space) (a : ℝ → ℝ) (p : ℝ × ℝ) :=
  circle (a p.2) + p.1 • (f p.2 - circle (a p.2))

theorem contract_smooth {f : ℝ → Space} {a : ℝ → ℝ} (cf : ContDiff ℝ 2 f)
    (ca : ContDiff ℝ 2 a) : ContDiff ℝ 2 (contract f a) := by
  unfold contract circle
  fun_prop

theorem contract_distance {f : ℝ → Space} {a : ℝ → ℝ} (h : ∀ t, ‖f t - circle (a t)‖ < 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ‖contract f a (s,t) - circle (a t)‖ < 1 := by
  simp only [contract,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) (h t)

theorem contract_period {B : Space → Space} {Ω : Set Space}
    (vac : VacuumField Ω B) (tube : ∀ (x : Space) (t : ℝ), ‖x - circle t‖ < 1 → x ∈ Ω)
    {f : ℝ → Space} {a : ℝ → ℝ} (cf : ContDiff ℝ 2 f) (ca : ContDiff ℝ 2 a)
    (pf : ∀ t, f (t+2*π) = f t) (pa : ∀ t, circle (a (t+2*π)) = circle (a t))
    (h : ∀ t, ‖f t - circle (a t)‖ < 1) :
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (f t)) (deriv f t)) =
    (∫ t in (0:ℝ)..2*π, inner ℝ (B (circle (a t))) (deriv (fun u => circle (a u)) t)) := by
  have eq := periodic_homotopy vac vac.isOpen (contract_smooth cf ca)
    (by intro s t; simp [contract,pa,pf])
    (fun _ hs t => tube _ _ (contract_distance h hs t))
  simpa only [contract,one_smul,add_sub_cancel,zero_smul,add_zero] using eq

end PlasmaLean.Circular.CoilControl
