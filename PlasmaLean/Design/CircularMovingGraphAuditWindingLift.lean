/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingAuditEquations
public import PlasmaLean.Design.CircularWindingAuditTranslation
public import PlasmaLean.Design.CircularScaledLimit

/-! # Holomorphic Hamilton–Jacobi lifts including both periods -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ReferenceAudit

open WindingAudit JetData

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

/-- Simultaneous holomorphic dependence and exact complex label equations
for the sequence produced by the pressure iteration. The initial
potential is recovered exactly when the target is the seed slope. -/
theorem pressure_lift (h : u.Sequence w G) :
    ∃ J : Lift, (ω = u.a → J 0 = u.seed 0) ∧
      AnalyticOnNhd ℂ (fun t => (J t).b) (ball 0 q.ρ) ∧
      AnalyticOnNhd ℂ (fun t => (J t).c) (ball 0 q.ρ) ∧
      (∀ z ∈ strip (q.s/2),
        AnalyticOnNhd ℂ (fun t => (J t).X z) (ball 0 q.ρ) ∧
        AnalyticOnNhd ℂ (fun t => (J t).W z) (ball 0 q.ρ) ∧
        AnalyticOnNhd ℂ (fun t => (J t).state z) (ball 0 q.ρ)) ∧
      ∀ t ∈ ball (0:ℂ) q.ρ, (t.im = 0 → (J t).real) ∧ Shifts (J t) (q.s/2) ∧
        AnalyticOnNhd ℂ (J t).X (strip (q.s/2)) ∧ AnalyticOnNhd ℂ (J t).W (strip (q.s/2)) ∧
        ∀ z ∈ strip (q.s/2),
          ‖((J t).state z).2.2.1 - 1‖ ≤ 1/4 ∧
          JetData.energy (u.H t z) ((J t).state z) = 0 ∧
          JetData.winding ω (u.V t z) ((J t).state z) = 0 := by
  refine ⟨limit G,fixed h,(periods_analytic h).1,(periods_analytic h).2,?_,?_⟩
  · intro z hz
    exact ⟨(analytic h hz).2.1,(analytic h hz).2.2,(analytic h hz).1⟩
  intro t ht
  obtain ⟨X,W,x,v⟩ := h.scaled_limit ht
  have f := labels h ht
  refine ⟨WindingAudit.real h ht,shifts h ht,?_,?_,fun _ a => ⟨jacobian h ht a,solved h ht a⟩⟩
  · intro z hz
    apply (x.analytic z hz).congr
    filter_upwards [(strip_open _).mem_nhds hz] with a ha
    exact tendsto_nhds_unique (x.lim a ha) (f.1 _ ha).2.1
  · intro z hz
    apply (v.analytic z hz).congr
    filter_upwards [(strip_open _).mem_nhds hz] with a ha
    exact tendsto_nhds_unique (v.lim a ha) (f.2 _ ha).2.1

end ReferenceAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
