/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureStripHamiltonian

/-! # Transfer the original twist, errors and period bounds without changing the strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}
variable {U : Set Phase}

/-- The controlled lift conditions with all functions specified solely on
their open domains. The phase domain may vary with the Hamiltonian. -/
structure LocalControlled (U : Set Phase) (H : Hamiltonian) (g : Labels) (s ρ K : ℝ) : Prop where
  periodic : LocalPeriodic H U
  lift : StripLift g s
  frame : ∀ z ∈ strip s, Frame K (g.state z)
  inside : ∀ z ∈ strip s, ball (atLift g z) ρ ⊆ U
  disc : ∀ z ∈ strip s, Disc H (atLift g z) ρ K
  twist : 1/K ≤ (mean (Q H g)).re

namespace LocalControlled
variable (a : LocalControlled U H g s ρ K)
include a

theorem same (p : 0 < ρ) (hz : z ∈ strip s) :
    extendH U H =ᶠ[𝓝 (atLift g z)] H :=
  extendH_agrees a.periodic.op (a.inside z hz (mem_ball_self p))

theorem extend (ps : 0 < s) (p : 0 < ρ) :
    Controlled (extendH U H) (extendLift s g) s ρ K := by
  refine ⟨⟨a.periodic.extend,a.lift.extend,?_,?_⟩,?_⟩
  · intro z hz
    rw [extend_state hz]
    exact a.frame z hz
  · intro z hz
    rw [extend_atLift hz]
    have h := a.disc z hz
    have eq : EqOn (extendH U H) H (ball (atLift g z) ρ) :=
      fun _ hv => indicator_of_mem (a.inside z hz hv) H
    exact ⟨h.hol.congr eq,fun _ hv => (congrArg norm (eq hv)).trans_le (h.bound _ hv)⟩
  have q : EqOn (Q (extendH U H) (extendLift s g)) (Q H g) (strip s) :=
    fun _ hz => extend_Q hz (a.same p hz)
  rw [mean_congr_on ps q]
  exact a.twist

theorem errors (p : 0 < ρ) (h : Errors H ω g s e) :
    Errors (extendH U H) ω (extendLift s g) s e := by
  intro z hz
  obtain ⟨i,j⟩ := extend_errors (g := g) (H := extendH U H) hz ω
  obtain ⟨k,l⟩ := errors_germ ω (a.same p hz)
  rw [i,j,k,l]
  exact h z hz

theorem real (r : RealOn H g s ρ) :
    RealOn (extendH U H) (extendLift s g) s ρ := by
  intro z hz v hv
  rw [extend_atLift hz] at hv
  have eq : extendH U H v = H v := indicator_of_mem (a.inside z hz hv) H
  rw [eq]
  exact r z hz v hv

/-- The corrected phase is in the original Hamiltonian domain. Thus
even the momentum derivative is evaluated on the original function. -/
theorem restrict (p : 0 < ρ) (k : 1 ≤ K) (le : t ≤ s)
    (d : ∀ z ∈ strip t, dist (h.state z) ((extendLift s g).state z) ≤ reach ρ K)
    (y : Solves (extendH U H) ω h t) :
    (∀ z ∈ strip t, atLift h z ∈ U) ∧ Solves H ω h t := by
  have m (z) (hz : z ∈ strip t) : atLift h z ∈ U := by
    have ht := smaller le hz
    have eq := d z hz
    rw [extend_state ht] at eq
    apply a.inside z ht
    rw [mem_ball]
    exact ((a.frame z ht).close k eq z.2).trans_lt (by linarith)
  refine ⟨m,?_⟩
  intro z hz
  obtain ⟨i,j⟩ := errors_germ (g := h) (z := z) ω (extendH_agrees (H := H) a.periodic.op (m z hz))
  rw [← i,← j]
  exact y z hz

end LocalControlled

theorem size_on_strip (le : t ≤ s) (h : Size t l (extendLift s g) e) : Size t l g e := by
  obtain ⟨x,w,i,j,k,u,b,bd⟩ := h
  refine ⟨x,w,i,j,k,u,b,?_⟩
  intro z hz
  have ht := smaller le hz
  have ax : xp (extendLift s g) =ᶠ[𝓝 z] xp g :=
    (extend_x ht).mono fun _ d => congrArg (· - _) d
  have aw : wp (extendLift s g) =ᶠ[𝓝 z] wp g := by
    filter_upwards [extend_w (g := g) ht] with y hy
    simp only [wp,hy]
    rfl
  have q := bd z hz
  rw [ax.eq_of_nhds,aw.eq_of_nhds,ax.fderiv_eq,aw.fderiv_eq] at q
  exact q

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
