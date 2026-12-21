/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularClockPrimitive

/-! # A lifted clock on the section torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology ENat

theorem clock_lift_order (n : ℕ) {f : ℝ × ℝ → ℝ} {ι m : ℝ} {V : ℝ → ℝ}
    (cf : ContDiff ℝ n f)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t))
    (cv : ContDiff ℝ n V) (pv : Function.Periodic V (2*π))
    (eq : ∀ x, V (x+2*π*ι)-V x = (∫ u in (0:ℝ)..2*π, f (x+u*ι,u))-m) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ n F ∧ (∀ x t, F (x+2*π,t) = F (x,t)) ∧
      (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ x t, HasDerivAt (fun u => F (x+u*ι,t+u)) (f (x,t)) 0 := by
  let h := fun x u : ℝ => f (x+u*ι,u)
  let J := fun x t : ℝ => ∫ u in (0:ℝ)..t, h x u
  let F := fun p : ℝ × ℝ => V (p.1-p.2*ι) + J (p.1-p.2*ι) p.2
  have ch (x : ℝ) : Continuous (h x) := cf.continuous.comp
    (f := fun u : ℝ => (x+u*ι,u)) (by fun_prop)
  have shift (x t : ℝ) :
      J x (t+2*π) = J x (2*π) + J (x+2*π*ι) t := by
    have e := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (h x) (2*π)
    have add (u : ℝ) : h x (u+2*π) = h (x+2*π*ι) u := by
      unfold h
      rw [pt,show x+(u+2*π)*ι=x+2*π*ι+u*ι by ring]
    simp only [add,zero_add] at e
    unfold J
    rw [e,intervalIntegral.integral_add_adjacent_intervals
      ((ch x).intervalIntegrable ..) ((ch x).intervalIntegrable ..)]
  refine ⟨F,?_,?_,?_,?_⟩
  · have c : ContDiff ℝ n (fun y : ℝ × ℝ => y.1-y.2*ι) := by fun_prop
    have j : ContDiff ℝ n (Function.uncurry J) := clock_primitive_order cf ι
    exact (cv.comp c).add (j.comp (c.prodMk contDiff_snd))
  · intro x t
    have add (u : ℝ) : h (x-t*ι+2*π) u = h (x-t*ι) u := by
      unfold h
      rw [add_right_comm (x-t*ι),px]
    dsimp only [F]
    rw [add_sub_right_comm,pv]
    simp only [J,add]
  · intro x t
    have b := eq (x-(t+2*π)*ι)
    change V _ - V _ = J _ (2*π) - m at b
    have a : x-(t+2*π)*ι+2*π*ι = x-t*ι := by ring
    rw [a] at b
    dsimp only [F]
    rw [shift,a]
    linarith
  intro x t
  let a := x-t*ι
  have d : HasDerivAt (J a) (h a t) t :=
    intervalIntegral.integral_hasDerivAt_right ((ch a).intervalIntegrable _ _)
      ((ch a).stronglyMeasurableAtFilter _ _) (ch a).continuousAt
  have e (u : ℝ) : x+u*ι-(t+u)*ι = a := by unfold a; ring
  have b : HasDerivAt (fun u : ℝ => t+u) 1 0 := (hasDerivAt_id' _).const_add _
  have d' : HasDerivAt (J a) (h a t) (t+0) := by simpa
  have da := (d'.comp 0 b).const_add (V a)
  have ha : h a t = f (x,t) := by simp [h,a]
  simp only [F,e]
  simpa only [ha,mul_one,Function.comp_def] using da

theorem clock_lift {f : ℝ × ℝ → ℝ} {ι m : ℝ} {V : ℝ → ℝ}
    (cf : ContDiff ℝ 17 f)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t))
    (cv : ContDiff ℝ 11 V) (pv : Function.Periodic V (2*π))
    (eq : ∀ x, V (x+2*π*ι)-V x = (∫ u in (0:ℝ)..2*π, f (x+u*ι,u))-m) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ 11 F ∧ (∀ x t, F (x+2*π,t) = F (x,t)) ∧
      (∀ x t, F (x,t+2*π) = F (x,t)+m) ∧
      ∀ x t, HasDerivAt (fun u => F (x+u*ι,t+u)) (f (x,t)) 0 :=
  clock_lift_order 11 (cf.of_le (by norm_num)) px pt cv pv eq

end PlasmaLean.Circular.Construction.Flow
