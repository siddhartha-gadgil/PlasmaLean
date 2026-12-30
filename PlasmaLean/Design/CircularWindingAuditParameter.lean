/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingAuditLimit

/-! # Pressure holomorphy of the full labels and angular derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

theorem parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {ρ : ℝ} {f : ℕ → ℂ → E} {g : ℂ → E} {v : ℕ → ℝ}
    (s : Summable v)
    (a : ∀ n, DifferentiableOn ℂ (f n) (ball 0 ρ))
    (d : ∀ n, ∀ t ∈ ball (0:ℂ) ρ, dist (f n t) (f (n+1) t) ≤ v n)
    (l : ∀ t ∈ ball (0:ℂ) ρ, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    AnalyticOnNhd ℂ g (ball 0 ρ) := by
  obtain ⟨b,y,_⟩ := uniform_steps s d
  have j := y.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall a) isOpen_ball
  have h : EqOn g b (ball 0 ρ) := fun t ht =>
    tendsto_nhds_unique (l t ht) (y.tendsto_at ht)
  exact (j.congr h).analyticOnNhd isOpen_ball

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

variable (h : u.Sequence w G)
include h

/-- Both full lifted functions, and all first derivatives, depend
holomorphically on the complex pressure parameter. -/
theorem analytic (hz : z ∈ strip (q.s/2)) :
    AnalyticOnNhd ℂ (fun t => (limit G t).state z) (ball 0 q.ρ) ∧
    AnalyticOnNhd ℂ (fun t => (limit G t).X z) (ball 0 q.ρ) ∧
    AnalyticOnNhd ℂ (fun t => (limit G t).W z) (ball 0 q.ρ) := by
  have m (n : ℕ) := smaller (q.run.floor n) hz
  have a := parameter (f := fun n t => (G n t).state z)
    q.run.budget.summable (fun n => (h.st n).smooth.values z (m n))
    (fun n t ht => by
      obtain ⟨d,e⟩ := h.up n
      rw [e,dist_comm]
      exact ((h.st n).step d ⟨ht,m (n+1)⟩).1.trans (half_le_self (q.cost_nn n)))
    (g := fun t => (limit G t).state z) (fun _ ht => state h ht hz)
  refine ⟨a,a.differentiableOn.fst.analyticOnNhd isOpen_ball,?_⟩
  refine parameter (f := fun n t => (G n t).W z)
    (q.run.budget.summable.mul_left (q.L^2 + 1 + ‖z.1‖ + (1+|ω|)*‖z.2‖))
    (fun n => (h.st n).smooth.potential z (m n)) ?_ (fun _ ht => ((labels h ht).2 z hz).2.1)
  intro n t ht
  obtain ⟨d,e⟩ := h.up n
  rw [e]
  exact d.potential_dist ⟨ht,m (n+1)⟩

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
