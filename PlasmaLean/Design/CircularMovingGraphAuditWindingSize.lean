/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingRectangle

/-! # A common complex bound on the compact cell and both periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {s C L M E : ℝ} {l l₀ : Labels}

/-- Only the seed is evaluated in the compactness step. All other
constants come from the common pressure schedule. -/
theorem size (hs : 0 < s) (h : ∀ z ∈ strip s, ContinuousAt l₀.W z)
    (L M : ℝ) (pe : 0 ≤ E) :
    ∃ C > (0:ℝ), ∀ x : ℝ, |x| ≤ M → ∀ l : Labels, Close l l₀ s L E x →
      Shifts l s → ‖l.b‖ ≤ C ∧ ‖l.c‖ ≤ C ∧ ∀ z ∈ cell s ×ˢ cell s, ‖l.W z‖ ≤ C := by
  let K := cell s ×ˢ cell s
  let m : Angles → ℝ := fun z => ‖l₀.W z‖ + (L^2+1+‖z.1‖+(1+M)*‖z.2‖)*E
  have k : IsCompact K := (cell_compact s).prod (cell_compact s)
  have c : ContinuousOn l₀.W K :=
    fun z hz => (h z (cell_strip hs hz)).continuousWithinAt
  have j : ContinuousOn m K := c.norm.add (by fun_prop)
  obtain ⟨D,d⟩ := k.exists_bound_of_continuousOn j
  have a : (0:ℂ) ∈ cell s := by simp [cell,two_pi_pos.le,(half_pos hs).le]
  have b : (2*π:ℂ) ∈ cell s := by simp [cell,two_pi_pos.le,(half_pos hs).le]
  have z : ((0:ℂ),(0:ℂ)) ∈ K := ⟨a,a⟩
  have z' := cell_strip hs z
  refine ⟨max 1 (max D (2*D/(2*π))),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx l q r
  have u (z : Angles) (hz : z ∈ K) : ‖l.W z‖ ≤ D := by
    apply le_trans _ ((le_abs_self (m z)).trans ((Real.norm_eq_abs _).symm.le.trans (d _ hz)))
    apply (norm_le_norm_sub_add _ (l₀.W z)).trans
    rw [add_comm,← dist_eq_norm]
    exact add_le_add le_rfl ((q.near _ (cell_strip hs hz)).2.1.trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hx) (norm_nonneg _))) pe))
  have price {v : ℂ} {y : Angles} (hy : y ∈ K)
      (e : l.W y = l.W (0,0) + 2*π*v) : ‖v‖ ≤ max 1 (max D (2*D/(2*π))) := by
    have p := (norm_sub_le (l.W y) (l.W (0,0))).trans (add_le_add (u _ hy) (u _ z))
    rw [e,add_sub_cancel_left,norm_mul,norm_mul] at p
    apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
    rw [le_div_iff₀' two_pi_pos]
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,two_mul] using p
  exact ⟨price (y := (2*π,0)) ⟨b,a⟩ (by simpa using r.wa 0 0 z'),
    price (y := (0,2*π)) ⟨a,b⟩ (by simpa using r.wu 0 0 z'),
    fun y hy => (u y hy).trans ((le_max_left _ _).trans (le_max_right _ _))⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
