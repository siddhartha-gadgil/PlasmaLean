/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledGraph

/-! # Newton limits at an arbitrary seed circulation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton.Setup.Sequence
open Set Filter Topology Metric

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  (h : u.Sequence w G) {b : ℂ}

include h

theorem disc_centered (seed : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = b) :
    Disc q.run.budget q.ρ (fun i t => (G i t).b - b) := by
  refine ⟨?_,fun i => (h.st i).smooth.period.sub_const _,?_⟩
  · intro t ht
    rw [h.init,seed t ht,sub_self]
  intro i t ht
  obtain ⟨d,eq⟩ := h.up i
  rw [dist_sub_right,eq,dist_comm,dist_eq_norm]
  simp only [Data.update,Labels.advance,add_sub_cancel_left]
  have bd := (d.reg t ht).valid.beta
  exact bd.trans ((w.atStep i).beta_le.trans
    (((w.atStep i).to_size (by norm_num)).trans (w.size_le i)))

theorem period_limit (seed : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = b) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 q.ρ) ∧
      ∀ t ∈ ball (0:ℂ) q.ρ, ‖B t-b‖ ≤ (∑' i, q.run.budget.cost i) ∧
        Tendsto (fun i => (G i t).b) atTop (𝓝 (B t)) := by
  have d := h.disc_centered seed
  obtain ⟨f,uf,bd⟩ := uniform_steps q.run.budget.summable d.step
  have hf := uf.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall d.hol)
    isOpen_ball
  refine ⟨fun t => f t+b,hf.add_const _,fun t ht => ⟨?_,?_⟩⟩
  · simpa [h.init,seed t ht] using bd t ht
  · simpa using (uf.tendsto_at ht).add_const b

theorem period_graph (seed : ∀ t ∈ ball (0:ℂ) q.ρ, (u.seed t).b = b) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 q.ρ) ∧
      (∀ t ∈ ball (0:ℂ) q.ρ, ‖B t-b‖ ≤ q.r/2 ∧
        Tendsto (fun i => (G i t).b) atTop (𝓝 (B t))) ∧
      ∀ {H V : Ham} {m M t : ℝ} {U : Domain H V m M},
        slice (u.seed t).X = Prod.fst → (t:ℂ) ∈ ball (0:ℂ) q.ρ → u.Compatible t U →
        ∃ g : TiltGraph H V (1/2) 2 ω (B t).re, (∀ z, (z,g.mom z) ∈ U.S) ∧
          AnalyticOnNhd ℝ g.F univ ∧ AnalyticOnNhd ℝ g.A univ := by
  obtain ⟨B,an,lim⟩ := h.period_limit seed
  refine ⟨B,an,fun t ht => ⟨(lim t ht).1.trans q.run.total,(lim t ht).2⟩,?_⟩
  intro H V m M t U init ht comp
  exact h.analytic_graph strip_analytic init ht comp
    (Complex.continuous_re.continuousAt.tendsto.comp (lim _ ht).2)

end PlasmaLean.Circular.CoilControl.Newton.Setup.Sequence
