/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3ParameterStep

/-! # Every step on arbitrary open parameter domains -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {U : Set ℂ} {H : ℂ → Hamiltonian} {g : Lift} {d : Course}

private theorem translate {f : ℂ → ℂ} {t : ℂ}
    (a : DifferentiableAt ℂ (fun v => f (v+t)) 0) : DifferentiableAt ℂ f t := by
  have h : DifferentiableAt ℂ (fun v => f (v+t)) (t-t) := by simpa using a
  simpa [Function.comp_def] using
    h.comp (f := fun x => x-t) t (show DifferentiableAt ℂ (fun x => x-t) t from differentiableAt_id.sub_const t)

/-- Translation to a centred parameter disc is independent of the
angle strip losses and of the Newton budget. -/
theorem Test.parameter_open (a : Test) (o : IsOpen U)
    (c : ∀ t ∈ U, Controlled (H t) (g t) a.s a.ρ a.K)
    (b : ∀ t ∈ U, Errors (H t) a.ω (g t) a.s a.e)
    (v : Varies H g U a.s a.ρ) (j : Separate g U a.s) :
    Separate (fun t => correct (H t) a.ω (g t)) U (a.s-4*a.δ) := by
  have near (t : ℂ) (u : t ∈ U) : ∃ r > (0:ℝ),
      Separate (fun y => correct (H (y+t)) a.ω (g (y+t))) (ball 0 r) (a.s-4*a.δ) := by
    obtain ⟨r,p,i⟩ := Metric.isOpen_iff.mp o t u
    have m {y : ℂ} (hy : y ∈ ball (0:ℂ) r) : y+t ∈ U := i (by
      simpa [mem_ball,dist_eq_norm] using hy)
    have C (y) (hy : y ∈ ball (0:ℂ) r) := c _ (m hy)
    have B (y) (hy : y ∈ ball (0:ℂ) r) := b _ (m hy)
    have V : Varies (fun y => H (y+t)) (fun y => g (y+t)) (ball 0 r) a.s a.ρ := by
      intro y hy z hz x hx
      exact (v _ (m hy) _ hz x hx).comp y (differentiableAt_id.add_const t)
    have J : Separate (fun y => g (y+t)) (ball 0 r) a.s := by
      constructor
      · exact fun _ hz y hy => (j.X _ hz _ (m hy)).comp y (differentiableAt_id.add_const t)
      · exact fun _ hz y hy => (j.W _ hz _ (m hy)).comp y (differentiableAt_id.add_const t)
    have D := J.jointly isOpen_ball (H := fun y => H (y+t)) (fun _ hy => (C _ hy).toChartBounds)
      a.scale.pos
    exact ⟨r,p,a.parameter C B V D⟩
  constructor
  · intro z hz t ht
    obtain ⟨_,p,q⟩ := near _ ht
    exact translate (q.X z hz _ (mem_ball_self p))
  · intro z hz t ht
    obtain ⟨_,p,q⟩ := near _ ht
    exact translate (q.W z hz _ (mem_ball_self p))

namespace Start
variable (a : ∀ t ∈ U, Start d (H t) (g t)) (v : Varies H g U d.s d.ρ)
include a v

theorem varies_inner (n : ℕ) :
    Varies H (fun t => path (H t) d.ω (g t) n) U (width d.s n) (d.ρ/2) := by
  intro t u z m x y
  have c := a t u
  have h := smaller (d.left n) m
  have l := (c.stage n).near m
  have e : dist (atLift (path (H t) d.ω (g t) n) z) (atLift (g t) z) ≤ d.ρ/8 :=
    (c.control.frame _ h).close d.one (l.trans (margin_lt d.positive d.one).le) z.2
  exact v t u z h x (ball_subset_ball' (by linarith [d.positive]) y)

theorem varying (o : IsOpen U) (j : Separate g U d.s) (n : ℕ) :
    Separate (fun t => path (H t) d.ω (g t) n) U (width d.s n) := by
  induction n with
  | zero => simpa [path,width,stride] using j
  | succ n ih =>
    rw [narrower]
    exact (d.test n).parameter_open o
      (fun t ht => ((a t ht).stage n).control (a t ht))
      (fun t ht => ((a t ht).stage n).errors) (varies_inner a v n) ih

end Start

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
