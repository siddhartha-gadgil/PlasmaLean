/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftSelection


/-! # Pressure dependence of arbitrary angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Real

open Metric Filter

open Topology

theorem strip_deriv_pressure {s A ρ : ℝ} {f : ℂ → Angular} (hs : 0 < s) (ha : 0 ≤ A)
    (hf : ∀ t ∈ ball (0:ℂ) ρ, StripFunction s A (f t))
    (hol : ∀ x y : ℝ, DifferentiableOn ℂ (fun t => f t (x,y)) (ball 0 ρ))
    {z : Angles} (hz : z ∈ strip s) (v : Angles) :
    DifferentiableOn ℂ (fun t => fderiv ℂ (f t) z v) (ball 0 ρ) := by
  obtain ⟨r,hr,rs⟩ := exists_between (max_lt hz.1 hz.2)
  obtain ⟨a,b⟩ := max_lt_iff.mp hr
  have pr := (abs_nonneg _).trans_lt a
  obtain ⟨σ,hσ,h⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (sub_pos.mpr hr))
  have us := (lt_min_iff.mp h).1.le
  have gap := (lt_min_iff.mp h).2
  have sr : σ < r := by linarith [le_max_left |z.1.im| |z.2.im|,abs_nonneg z.1.im]
  have mem : z ∈ strip (r-σ) :=
    ⟨by linarith [le_max_left |z.1.im| |z.2.im|],by linarith [le_max_right |z.1.im| |z.2.im|]⟩
  refine (hol_sum (g := fun k t => coeff2 (f t) k * wave k z * phaseK k v)
    ((major_sum ha hσ us 1).1.mul_right ‖v‖) ?_ ?_).congr ?_
  · intro k t ht
    exact ((modeD (coeff2 (f t)) k z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((hf t ht).decay pr rs).dterm ha hσ mem k) (norm_nonneg _))
  · exact fun k => ((coeff_parameter hs hf hol k).mul_const _).mul_const _
  · intro t ht
    have eq : series (coeff2 (f t)) =ᶠ[𝓝 z] f t := by
      filter_upwards [(strip_open _).mem_nhds mem] with w hw
      exact (hf t ht).expand ha rs hσ us sr w hw
    rw [← eq.fderiv_eq]
    exact ((hf t ht).decay pr rs).apply ha hσ us mem v

end PlasmaLean.Circular.CoilControl.Newton
