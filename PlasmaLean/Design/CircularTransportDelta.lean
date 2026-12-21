/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransportRegular
public import PlasmaLean.Design.CircularTransportPath

/-! # Size of the five entries of the Newton increment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

def amp (p : Scale) (L : ℝ) := 3*L^2 + 2*L + 2 + |p.ω|

theorem Regular.displacement {p : Scale} {b : Sources} {j : Angles → JetData} {L : ℝ}
    (h : Regular p b j L) {z : Angles} (hz : z ∈ strip (p.s-p.σ-p.σ)) :
    ‖(j z).delta (b.step p.ω z)‖ ≤ amp p L * size p := by
  have wide := smaller (sub_le_self _ p.hs.le) (smaller (sub_le_self _ p.hs.le) hz)
  obtain ⟨xi,xa,xu,va,vu,be,ka⟩ := step_bound h.valid hz
  have ns := p.he.trans p.e_le_size
  have nj := h.J.bound z wide
  have np := h.P.bound z wide
  have pl := h.pos
  have mul {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x*y‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have plus {x y : ℂ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
      ‖x+y‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hx hy)
  have x := mul nj xi
  have a := h.factor hz h.J (1,0) (by simp [Prod.norm_def])
  have u := h.factor hz h.J (0,1) (by simp [Prod.norm_def])
  have c := h.factor hz h.P (1,0) (by simp [Prod.norm_def])
  have e := h.factor hz h.P (0,1) (by simp [Prod.norm_def])
  rw [← h.Ja _ wide] at a
  rw [← h.Ju _ wide] at u
  rw [← h.Pa _ wide] at c
  rw [← h.Pu _ wide] at e
  have ja := plus a (mul nj xa)
  have ju := plus u (mul nj xu)
  have wa := plus (plus (plus (mul c nj) (mul np ja)) va) be
  have wu := plus (plus (plus (mul e nj) (mul np ju)) vu) ka
  simp only [JetData.delta,Prod.norm_def,max_le_iff,JetData.dWa,JetData.dWu,JetData.dJ,
    JetData.dXu,JetData.dX,amp] at *
  rw [mul_assoc (j z).Pu, mul_comm (b.step p.ω z).ξ] at wu
  rw [mul_assoc (j z).Pa, mul_comm (b.step p.ω z).ξ] at wa
  have l1 := mul_nonneg pl ns
  have l2 := mul_nonneg (sq_nonneg L) ns
  have l3 := mul_nonneg (abs_nonneg p.ω) ns
  refine ⟨x.trans ?_,ju.trans ?_,ja.trans ?_,wu.trans ?_,wa.trans ?_⟩ <;> linarith

end PlasmaLean.Circular.CoilControl.Newton
