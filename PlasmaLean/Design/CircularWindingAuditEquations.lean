/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingAuditLimit

/-! # Exact complex Hamilton–Jacobi and straightening equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

open JetData
variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

variable (h : u.Sequence w G)
include h

theorem near (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.s/2)) :
    dist ((limit G t).state z) ((u.seed t).state z) ≤ q.r/2 := by
  refine le_of_tendsto ((state h ht hz).dist tendsto_const_nhds) ?_
  filter_upwards with n
  exact ((h.st n).near t ht z (smaller (q.run.floor n) hz)).trans (q.spent_le n)

theorem jacobian (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.s/2)) :
    ‖((limit G t).state z).2.2.1 - 1‖ ≤ 1/4 := by
  apply le_of_tendsto (((state h ht hz).snd_nhds.snd_nhds.fst_nhds.sub_const 1).norm)
  exact .of_forall fun n => (h.st n).jacobian ht (smaller (q.run.floor n) hz)

theorem solved (ht : t ∈ ball (0:ℂ) q.ρ) (hz : z ∈ strip (q.s/2)) :
    energy (u.H t z) ((limit G t).state z) = 0 ∧
    winding ω (u.V t z) ((limit G t).state z) = 0 := by
  obtain ⟨d,_⟩ := h.up 0
  have hz₀ : z ∈ strip (w.atStep 0).s := smaller (q.run.floor 0) hz
  obtain ⟨a,b⟩ := d.bounds t ht z hz₀
  rw [← d.base _ ht _ hz₀] at a b
  have l : (d.j t z).freq = (ω:ℂ) := (d.reg t ht).freq z hz₀
  rw [l,h.init] at b
  rw [h.init] at a
  have mem : (limit G t).state z ∈ ball ((u.seed t).state z) q.r :=
    (near h ht hz).trans_lt (half_lt_self q.hr)
  have e (n : ℕ) := (h.st n).error t ht z (smaller (q.run.floor n) hz)
  simp only [Setup.defect,errorSize,max_le_iff] at e
  have y := (a.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds mem)).tendsto.comp
    (state h ht hz)
  have f := (b.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds mem)).tendsto.comp
    (state h ht hz)
  constructor
  · exact norm_eq_zero.mp (q.run.budget.exact_zero y.norm (fun n => by rw [abs_of_nonneg (norm_nonneg _)]; exact (e n).1))
  · exact norm_eq_zero.mp (q.run.budget.exact_zero f.norm (fun n => by rw [abs_of_nonneg (norm_nonneg _)]; exact (e n).2.1))

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
