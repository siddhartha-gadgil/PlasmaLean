/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularWindingAuditParameter
public import PlasmaLean.Design.CircularWindingAuditPeriods

/-! # Quasiperiods, their analytic dependence, and the exact base point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace WindingAudit

structure Shifts (g : Labels) (s : ℝ) : Prop where
  xa : ∀ (a v : ℂ), (a,v) ∈ strip s → g.X (a+2*π,v) = g.X (a,v)+2*π
  xu : ∀ (a v : ℂ), (a,v) ∈ strip s → g.X (a,v+2*π) = g.X (a,v)
  wa : ∀ (a v : ℂ), (a,v) ∈ strip s → g.W (a+2*π,v) = g.W (a,v)+2*π*g.b
  wu : ∀ (a v : ℂ), (a,v) ∈ strip s → g.W (a,v+2*π) = g.W (a,v)+2*π*g.c

variable {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω} {G : ℕ → Lift}
  {t : ℂ} {z : Angles}

variable (h : u.Sequence w G)
include h

theorem shifts (ht : t ∈ ball (0:ℂ) q.ρ) : Shifts (limit G t) (q.s/2) := by
  obtain ⟨x,v⟩ := labels h ht
  obtain ⟨b,c,_⟩ := periods h ht
  have s (n) := (h.st n).smooth.smooth _ ht
  constructor
  · intro a u l
    exact tendsto_nhds_unique (x (a+2*π,u) (by simpa [strip] using l)).2.1
      (((x _ l).2.1.add_const (2*(π:ℂ))).congr' (.of_forall fun n => ((s n).xa a u).symm))
  · intro a u l
    exact tendsto_nhds_unique (x (a,u+2*π) (by simpa [strip] using l)).2.1
      ((x _ l).2.1.congr' (.of_forall fun n => ((s n).xu a u).symm))
  · intro a u l
    exact tendsto_nhds_unique (v (a+2*π,u) (by simpa [strip] using l)).2.1
      (((v _ l).2.1.add (b.const_mul (2*(π:ℂ)))).congr' (.of_forall fun n => ((s n).wa a u).symm))
  · intro a u l
    exact tendsto_nhds_unique (v (a,u+2*π) (by simpa [strip] using l)).2.1
      (((v _ l).2.1.add (c.const_mul (2*(π:ℂ)))).congr' (.of_forall fun n => ((s n).wu a u).symm))

theorem periods_analytic :
    AnalyticOnNhd ℂ (fun t => (limit G t).b) (ball 0 q.ρ) ∧
    AnalyticOnNhd ℂ (fun t => (limit G t).c) (ball 0 q.ρ) := by
  have a := (analytic h (z := (0,0)) (by simp [strip,positive q])).2.2.differentiableOn
  have b := (analytic h (z := (2*π,0)) (by simp [strip,positive q])).2.2.differentiableOn
  have c := (analytic h (z := (0,2*π)) (by simp [strip,positive q])).2.2.differentiableOn
  constructor
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact ((b.sub a).div_const (2*(π:ℂ))).congr (fun _ ht => (periods h ht).2.2.1)
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact ((c.sub a).div_const (2*(π:ℂ))).congr (fun _ ht => (periods h ht).2.2.2)

theorem fixed (e : ω = u.a) : limit G 0 = u.seed 0 := by
  have f : ∀ n, G n 0 = u.seed 0 := fun n => (h.st n).fixed e
  have k (v : ℂ) : limUnder atTop (fun _ : ℕ => v) = v := tendsto_const_nhds.limUnder_eq
  simp only [limit,f,k]

end WindingAudit
end PlasmaLean.Circular.CoilControl.Newton
