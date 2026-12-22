/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTail
public import PlasmaLean.Design.CircularMovingBeta

/-! # Affine approximation to the exact period on a complex parameter disc -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric


namespace Setup
variable {q : Plan} {u : Setup q} {freq : ℝ} {w : Allowed q freq}

def FirstBounds (u : Setup q) (w : Allowed q freq)
    (D A B C K Q : ℝ) (t : ℂ → ℂ) :=
  ∀ d : u.Data (w.atStep 0) u.seed, ∀ z ∈ ball (0:ℂ) q.ρ,
    ‖t z‖ ≤ K*D ∧
    (∀ v ∈ strip (w.atStep 0).s, ‖(d.f z).E v‖ ≤ A*D^2) ∧
    ‖mean (d.f z).T-t z‖ ≤ B*D^2 ∧ ‖mean (d.f z).Q-(Q:ℂ)‖ ≤ C*D

def firstCost (p : Scale) (A B C K Q : ℝ) :=
  (B+p.M*p.slope (A+A)+K*C/Q)/p.m

theorem Sequence.period_affine {G : ℕ → Lift} (h : u.Sequence w G) {b : ℂ}
    {D A B C K Q : ℝ} {t : ℂ → ℂ} (pq : 0 < Q)
    (seed : ∀ z ∈ ball (0:ℂ) q.ρ, (u.seed z).b = b)
    (bounds : u.FirstBounds w D A B C K Q t)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) q.ρ) {v : ℂ}
    (lim : Tendsto (fun i => (G i z).b) atTop (𝓝 v)) :
    ‖v - (b - t z / (Q:ℂ))‖ ≤ q.run.budget.tailFactor*q.e^2 +
      firstCost (w.atStep 0) A B C K Q * D^2 := by
  have tail := h.period_tail seed hz lim
  have first : ∃ d : u.Data (w.atStep 0) u.seed, G 1 = d.update := by
    have s := h.up 0
    rw [h.init] at s
    exact s
  obtain ⟨d,e⟩ := first
  obtain ⟨dr,small,dt,dq⟩ := bounds d z hz
  have bet := (d.reg z hz).valid.first_beta (Complex.ofReal_ne_zero.mpr pq.ne') dr small dt dq
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pq] at bet
  rw [show v - (b - t z / (Q:ℂ)) = v - (G 1 z).b +
      ((d.f z).beta (w.atStep 0).ω + t z / (Q:ℂ)) by
    rw [e]; simp only [Data.update,Labels.advance,seed z hz]; ring]
  exact (norm_add_le _ _).trans (add_le_add tail bet)

end Setup
end PlasmaLean.Circular.CoilControl.Newton
