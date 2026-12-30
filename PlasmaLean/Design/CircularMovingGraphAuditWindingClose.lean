/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditWindingModels

/-! # Normalized complex bounds for the prescribed limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

structure Close (l l₀ : Labels) (s L E ω : ℝ) : Prop where
  x : AnalyticOnNhd ℂ l.X (strip s)
  y : AnalyticOnNhd ℂ l.W (strip s)
  near : ∀ z ∈ strip s, dist (l.X z) (l₀.X z) ≤ E/2 ∧
    dist (l.W z) (l₀.W z) ≤ (L^2+1+‖z.1‖+(1+|ω|)*‖z.2‖)*E ∧
    dist (fderiv ℂ l.X z) (fderiv ℂ l₀.X z) ≤ E ∧ dist (fderiv ℂ l.W z) (fderiv ℂ l₀.W z) ≤ E

variable (h : u.Sequence w G)
include h

theorem close {E : ℝ} (p : (∑' n, q.run.budget.cost n) ≤ E) (ht : t ∈ ball (0:ℂ) q.ρ) :
    Close (limit G t) (u.seed t) (q.s/2) q.L E ω := by
  obtain ⟨X,W,x,v⟩ := h.scaled_limit ht
  have f := labels h ht
  have ex (z) (hz : z ∈ strip (q.s/2)) : X =ᶠ[𝓝 z] (limit G t).X := by
    filter_upwards [(strip_open _).mem_nhds hz] with a ha
    exact tendsto_nhds_unique (x.lim a ha) (f.1 _ ha).2.1
  have ev (z) (hz : z ∈ strip (q.s/2)) : W =ᶠ[𝓝 z] (limit G t).W := by
    filter_upwards [(strip_open _).mem_nhds hz] with a ha
    exact tendsto_nhds_unique (v.lim a ha) (f.2 _ ha).2.1
  refine ⟨fun z hz => (x.analytic z hz).congr (ex z hz),
    fun z hz => (v.analytic z hz).congr (ev z hz),?_⟩
  intro z hz
  rw [← (ex z hz).eq_of_nhds,← (ev z hz).eq_of_nhds,
    ← (ex z hz).fderiv_eq,← (ev z hz).fderiv_eq]
  exact ⟨(x.bound z hz).trans (by rw [one_div,inv_mul_eq_div]; gcongr),
    (v.bound z hz).trans (mul_le_mul_of_nonneg_left p (by positivity)),
    (x.dbound z hz).trans p,(v.dbound z hz).trans p⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
