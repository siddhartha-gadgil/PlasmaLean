/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportTaylor
public import PlasmaLean.Design.CircularTransportDelta

/-! # A quadratic remainder from a fixed neighborhood of each state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric

structure LocalBound (F : State5 → ℂ) (x : State5) (r B : ℝ) : Prop where
  hol : DifferentiableOn ℂ F (ball x r)
  bound : ∀ y ∈ ball x r, ‖F y‖ ≤ B

theorem LocalBound.step {F : State5 → ℂ} {x v : State5} {r B δ A : ℝ} {D : ℂ}
    (h : LocalBound F x r B) (pr : 0 < r) (pd : 0 ≤ δ) (small : δ ≤ 1/2)
    (dv : ‖v‖ ≤ δ*r) (der : HasDerivAt (fun t : ℂ => F (x+t • v)) D 0)
    (lin : ‖F x + D‖ ≤ A) : ‖F (x+v)‖ ≤ A + 16*B*δ^2 := by
  rcases pd.eq_or_lt with eq|pos
  · subst δ
    have zv : v = 0 := norm_le_zero_iff.mp (by simpa using dv)
    subst v
    have dz : D = 0 := by simpa using der.deriv.symm
    simpa [dz] using lin
  let g := fun t : ℂ => x+t • v
  have inc : MapsTo g (ball 0 (1/δ)) (ball x r) := by
    intro t ht
    rw [mem_ball,dist_zero_right] at ht
    rw [mem_ball,dist_eq_norm]
    simp only [g,add_sub_cancel_left,norm_smul]
    calc
      _ ≤ ‖t‖ * (δ*r) := mul_le_mul_of_nonneg_left dv (norm_nonneg _)
      _ < 1/δ * (δ*r) := mul_lt_mul_of_pos_right ht (mul_pos pos pr)
      _ = r := by field_simp
  have dg : DifferentiableOn ℂ g (ball 0 (1/δ)) := by unfold g; fun_prop
  have rem := disc_remainder pos small (h.hol.comp dg inc)
    (fun z hz => h.bound _ (inc hz))
  change ‖F (x+(1:ℂ) • v) - F (x+(0:ℂ) • v) -
    deriv (fun z : ℂ => F (x+z • v)) 0‖ ≤ _ at rem
  rw [der.deriv,one_smul,zero_smul,add_zero] at rem
  convert (norm_add_le _ _).trans (add_le_add lin rem) using 2
  ring

end PlasmaLean.Circular.CoilControl.Newton
