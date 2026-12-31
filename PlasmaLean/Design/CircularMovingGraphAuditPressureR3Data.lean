/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareData
public import PlasmaLean.Design.CircularWindingAuditLimit
public import Mathlib.Analysis.Complex.Schwarz
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-! # General periodic Hamiltonians and controlled lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- The components are ordered as `(u,x,P)`, so a norm ball is the open
polydisc in all three variables used in the pressure iteration. -/
abbrev Phase := ℂ × Angles
abbrev Hamiltonian := Phase → ℂ

def part (H : Hamiltonian) : Hamiltonian := fun p =>
  fderiv ℂ (fun y : Angles => H (p.1,y)) p.2 (0,1)

def slice (H : Hamiltonian) (z : Angles) (y : Angles) := H (z.2,y)
def atLift (g : Labels) (z : Angles) : Phase := (z.2,g.phase z)

structure Periodic (H : Hamiltonian) : Prop where
  x : ∀ u x p, H (u,x+2*π,p) = H (u,x,p)
  u : ∀ u x p, H (u+2*π,x,p) = H (u,x,p)

def jets (H : Hamiltonian) (g : Labels) (ω : ℝ) := g.jet ω (slice H) (slice (part H))
def terms (H : Hamiltonian) (g : Labels) (ω : ℝ) := g.sources ω (slice H) (slice (part H))
def correct (H : Hamiltonian) (ω : ℝ) (g : Labels) :=
  g.advance ω (terms H g ω) (jets H g ω)

def Q (H : Hamiltonian) (g : Labels) : Angular :=
  fun z => part (part H) (atLift g z) / (g.jac z)^2

/-- Bounds on the four first derivatives and on the reciprocal Jacobian. -/
structure Frame (K : ℝ) (v : State5) : Prop where
  lower : 1/K ≤ ‖v.2.2.1‖
  xa : ‖v.2.2.1‖ ≤ K
  xu : ‖v.2.1‖ ≤ K
  wa : ‖v.2.2.2.2‖ ≤ K
  wu : ‖v.2.2.2.1‖ ≤ K

/-- The analytic domain and bound are required only on the prescribed balls. -/
structure Disc (H : Hamiltonian) (w : Phase) (ρ K : ℝ) : Prop where
  hol : DifferentiableOn ℂ H (ball w ρ)
  bound : ∀ v ∈ ball w ρ, ‖H v‖ ≤ K

/-- Global periodic representatives with analytic hypotheses on the open strip. -/
structure ChartBounds (H : Hamiltonian) (g : Labels) (s ρ K : ℝ) : Prop where
  periodic : Periodic H
  smooth : g.Smooth s
  frame : ∀ z ∈ strip s, Frame K (g.state z)
  disc : ∀ z ∈ strip s, Disc H (atLift g z) ρ K

/-- Only the mean twist has a lower bound. -/
structure Controlled (H : Hamiltonian) (g : Labels) (s ρ K : ℝ) : Prop
    extends ChartBounds H g s ρ K where
  twist : 1/K ≤ (mean (Q H g)).re

def Errors (H : Hamiltonian) (ω : ℝ) (g : Labels) (s e : ℝ) :=
  ∀ z ∈ strip s, ‖(jets H g ω z).E‖ ≤ e ∧ ‖(jets H g ω z).R‖ ≤ e

def Solves (H : Hamiltonian) (ω : ℝ) (g : Labels) (s : ℝ) :=
  ∀ z ∈ strip s, (jets H g ω z).E = 0 ∧ (jets H g ω z).R = 0 ∧ g.jac z ≠ 0

def RealOn (H : Hamiltonian) (g : Labels) (s ρ : ℝ) :=
  ∀ z ∈ strip s, ∀ v ∈ ball (atLift g z) ρ,
    v.1.im = 0 → v.2.1.im = 0 → v.2.2.im = 0 → (H v).im = 0

/-- The two periodic parts. -/
def xp (g : Labels) : Angular := fun z => g.X z - z.1
def wp (g : Labels) : Angular := fun z => g.W z - g.b*z.1 - g.c*z.2

/-- Increment norm used during the iteration, uniformly equivalent to the
sum of the two period differences and the six strip norms in the statement. -/
structure Change (s : ℝ) (g h : Labels) (b : ℝ) : Prop where
  first : dist g.b h.b ≤ b
  second : dist g.c h.c ≤ b
  state : ∀ z ∈ strip s, dist (g.state z) (h.state z) ≤ b
  potential : ∀ z ∈ strip s, dist (wp g z) (wp h z) ≤ b

/-- No auxiliary derivative assumptions are needed for the label convention. -/
theorem smooth_of_holomorphic {g : Labels} {s : ℝ}
    (dx : DifferentiableOn ℂ g.X (strip s)) (dw : DifferentiableOn ℂ g.W (strip s))
    (xa : ∀ a u, g.X (a+2*π,u) = g.X (a,u)+2*π)
    (xu : ∀ a u, g.X (a,u+2*π) = g.X (a,u))
    (wa : ∀ a u, g.W (a+2*π,u) = g.W (a,u)+2*π*g.b)
    (wu : ∀ a u, g.W (a,u+2*π) = g.W (a,u)+2*π*g.c) : g.Smooth s :=
  ⟨fun _ hz => (dx.analyticAt_of_finiteDimensional ((strip_open _).mem_nhds hz)).contDiffAt,
   fun _ hz => (dw.analyticAt_of_finiteDimensional ((strip_open _).mem_nhds hz)).contDiffAt,
   xa, xu, wa, wu⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
