/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftCost

/-! # Preservation of the state neighborhood and residual bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open Metric JetData
namespace Setup
variable {q : Plan} {u : Setup q} {g : Lift} {ω : ℝ} {n : ℕ}
  {w : Allowed q ω}

def GoodAt (q : Plan) (n : ℕ) (t : ℂ) (z : Angles) :=
  t ∈ ball (0:ℂ) q.ρ ∧ z ∈ strip (q.run.width n)

theorem GoodAt.before {t : ℂ} {z : Angles} (a : GoodAt q (n+1) t z) :
    GoodAt q n t z := by
  refine ⟨a.1,smaller ?_ a.2⟩
  rw [q.run.shrink]
  linarith [q.run.pos n]

theorem GoodAt.inner {t : ℂ} {z : Angles} (a : GoodAt q (n+1) t z) (w : Allowed q ω) :
    z ∈ strip ((w.atStep n).s-(w.atStep n).σ-(w.atStep n).σ) := by
  simpa only [q.run.shrink] using! a.2

theorem Stage.step (h : u.Stage ω n g) (d : u.Data (w.atStep n) g)
    {t : ℂ} {z : Angles} (a : GoodAt q (n+1) t z) :
    dist ((d.update t).state z) ((g t).state z) ≤ q.run.budget.cost n / 2 ∧
    u.defect ω d.update t z ≤ q.run.budget.e (n+1) := by
  have hz := a.before.2
  have sm := h.smooth.smooth t a.1
  have st := d.base t a.1 z hz
  have reg := d.reg t a.1
  have up : (d.update t).state z =
      (d.j t z).base + (d.j t z).delta ((d.f t).step ω z) :=
    reg.read_update (a.inner w) ((sm.x z hz).differentiableAt (by norm_num))
      ((sm.w z hz).differentiableAt (by norm_num)) st
  have near := h.jacobian a.1 hz
  rw [st] at near
  obtain ⟨e,v,dh,dv⟩ := d.values t a.1 z hz
  obtain ⟨be,bv⟩ := d.bounds t a.1 z hz
  have next := reg.next_error q.hr (w.small n) (a.inner w) e v dh dv be bv near q.cap
  constructor
  · rw [up,st,dist_eq_norm,add_sub_cancel_left]
    exact (reg.displacement (a.inner w)).trans (w.half n)
  · unfold defect
    rw [up,← show (d.j t z).freq = (ω:ℂ) from reg.freq z hz]
    exact next.2.trans (w.quadratic n)

end Setup

end PlasmaLean.Circular.CoilControl.Newton
