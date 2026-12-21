/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftIteration

/-! # Control of the growing affine part of the potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {g : Lift} {ω : ℝ} {n : ℕ}
  {w : Allowed q ω}

theorem Data.potential_dist (d : u.Data (w.atStep n) g) {t : ℂ} {z : Angles}
    (a : GoodAt q (n+1) t z) :
    dist ((g t).W z) ((d.update t).W z) ≤
      (q.L^2 + 1 + ‖z.1‖ + (1+|ω|)*‖z.2‖) * q.run.budget.cost n := by
  let p := w.atStep n
  have h := d.reg t a.1
  have hz := a.inner w
  have mid := smaller (sub_le_self _ p.hs.le) hz
  have xi := (step_bound h.valid hz).1.trans (w.size_le n)
  have be := h.valid.beta.trans (p.beta_le.trans ((p.to_size (by norm_num)).trans (w.size_le n)))
  have ka := (step_bound h.valid hz).2.2.2.2.2.2.trans
    (mul_le_mul_of_nonneg_left (w.size_le n) (by positivity))
  have value : p.value p.first ≤ p.slope p.first := by
    have x := p.first_nn
    have y := p.hs
    have v := p.hp
    unfold Scale.value Scale.slope
    field_simp
    nlinarith [mul_le_of_le_one_left x p.hu]
  have bv := (h.valid.energy.1.bound z mid).trans
    (value.trans (p.slope_first_le.trans ((p.to_size (by norm_num)).trans (w.size_le n))))
  have m := h.P.bound z a.before.2
  have j := h.J.bound z a.before.2
  have mul {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x*y‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have plus {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hx hy)
  have bd := plus (plus (plus (mul (mul m j) xi) bv)
    (mul be (le_refl ‖z.1‖))) (mul ka (le_refl ‖z.2‖))
  rw [dist_comm,dist_eq_norm]
  simp only [update,Labels.advance,updateW,add_assoc,add_sub_cancel_left]
  simp only [add_assoc] at bd
  refine bd.trans (le_of_eq ?_)
  rw [show (w.atStep n).ω = ω from rfl]
  ring

end Setup

end PlasmaLean.Circular.CoilControl.Newton
