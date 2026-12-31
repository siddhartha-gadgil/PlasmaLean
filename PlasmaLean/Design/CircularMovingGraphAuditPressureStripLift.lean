/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Size

/-! # Pressure lifts specified only on the open strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

namespace PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

variable {s t ρ K ω e : ℝ} {g h l : Labels} {H G : Hamiltonian} {z : Angles}

/-- All four deck relations are required only on the strip of holomorphy. -/
structure StripLift (g : Labels) (s : ℝ) : Prop where
  x : DifferentiableOn ℂ g.X (strip s)
  w : DifferentiableOn ℂ g.W (strip s)
  xa : ∀ a u : ℂ, (a,u) ∈ strip s → g.X (a+2*π,u) = g.X (a,u)+2*π
  xu : ∀ a u : ℂ, (a,u) ∈ strip s → g.X (a,u+2*π) = g.X (a,u)
  wa : ∀ a u : ℂ, (a,u) ∈ strip s → g.W (a+2*π,u) = g.W (a,u)+2*π*g.b
  wu : ∀ a u : ℂ, (a,u) ∈ strip s → g.W (a,u+2*π) = g.W (a,u)+2*π*g.c

/-- Extend the periodic parts by zero. No assumption is placed on their
boundary values, or on differentiability at the edges of the strip. -/
def extendLift (s : ℝ) (g : Labels) : Labels := by
  classical
  exact ⟨fun z => if z ∈ strip s then g.X z else z.1,
    fun z => if z ∈ strip s then g.W z else g.b*z.1+g.c*z.2, g.b, g.c⟩

theorem extend_x (hz : z ∈ strip s) :
    (extendLift s g).X =ᶠ[𝓝 z] g.X := by
  filter_upwards [(strip_open s).eventually_mem hz] with y hy
  simp [extendLift,hy]

theorem extend_w (hz : z ∈ strip s) :
    (extendLift s g).W =ᶠ[𝓝 z] g.W := by
  filter_upwards [(strip_open s).eventually_mem hz] with y hy
  simp [extendLift,hy]

theorem StripLift.extend (l : StripLift g s) : (extendLift s g).Smooth s := by
  have xa (a u : ℂ) : (a+2*π,u) ∈ strip s ↔ (a,u) ∈ strip s := by simp [strip]
  have xu (a u : ℂ) : (a,u+2*π) ∈ strip s ↔ (a,u) ∈ strip s := by simp [strip]
  refine smooth_of_holomorphic (l.x.congr fun _ hz => (extend_x hz).eq_of_nhds)
    (l.w.congr fun _ hz => (extend_w hz).eq_of_nhds) ?_ ?_ ?_ ?_
  · intro a u
    by_cases h : (a,u) ∈ strip s
    · simp [extendLift,xa,h,l.xa _ _ h]
    simp [extendLift,xa,h]
  · intro a u
    by_cases h : (a,u) ∈ strip s
    · simp [extendLift,xu,h,l.xu _ _ h]
    simp [extendLift,xu,h]
  · intro a u
    by_cases h : (a,u) ∈ strip s
    · simp [extendLift,xa,h,l.wa _ _ h]
    simp [extendLift,xa,h]
    ring
  · intro a u
    by_cases h : (a,u) ∈ strip s
    · simp [extendLift,xu,h,l.wu _ _ h]
    simp [extendLift,xu,h]
    ring

theorem extend_real (ps : 0 < s) (r : g.real) : (extendLift s g).real := by
  constructor
  · intro a u
    rw [(extend_x (g := g) (s := s) (z := (a,u)) (by simp [strip,ps])).eq_of_nhds]
    exact r.1 a u
  · intro a u
    rw [(extend_w (g := g) (s := s) (z := (a,u)) (by simp [strip,ps])).eq_of_nhds]
    exact r.2 a u

theorem extend_state (hz : z ∈ strip s) : (extendLift s g).state z = g.state z := by
  simp only [Labels.state,readState,(extend_x (g := g) hz).eq_of_nhds,
    (extend_x (g := g) hz).fderiv_eq,(extend_w (g := g) hz).fderiv_eq]

theorem extend_atLift (hz : z ∈ strip s) : atLift (extendLift s g) z = atLift g z := by
  simp only [atLift,Labels.phase,Labels.mom,Labels.jac,(extend_x (g := g) hz).eq_of_nhds,
    (extend_x (g := g) hz).fderiv_eq,(extend_w (g := g) hz).fderiv_eq]

end PressureAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
