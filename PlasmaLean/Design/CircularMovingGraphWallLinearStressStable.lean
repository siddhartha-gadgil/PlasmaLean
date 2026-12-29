/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressNeutral
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressReading

/-! # Joint fixed-wall statement for the second-order linear dynamics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (r : Evolution u s) (k : Audit.Labels u s)

/-- One graph completion and one set of observables, for all displacements
and velocities. The second-order scalar weak problem has no separate unknown
velocity and assumes no differentiability in the form norm. -/
structure Dynamics : Prop where
  domain : range s.j = {w | Intrinsic v i o Ψ ρ σ w}
  reading : Reading u s r k
  generator : Generator u s r k
  unique : ∀ (x : s.V) (w : Dilation.KineticSpace v), ∃! f, Weak s.j x w f
  observed : ∀ x w f, Weak s.j x w f → Observed u s r k x w f
  growth : ∀ x w f, Weak s.j x w f → ∀ t : ℝ,
    ‖s.j (f t)‖ ≤ ‖s.j x‖ + |t| * √(energy u s (x,w))
  neutral : Neutral u s r k

/-- The wall and the constant C are chosen before the adiabatic exponent
and both mass densities. -/
def Linear : Prop :=
  ∀ γ ρ σ : ℝ, 0 < γ → 0 < ρ → 0 < σ →
  ∃ (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
    (r : Evolution u s) (k : Audit.Labels u s), Dynamics u s r k

theorem dynamics (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    Dynamics u s r k :=
  ⟨intrinsic_domain u s pm pp pq pg hr hs,reading u s r k hr hs,
    generator u s r k pm pp pq pg hr hs,cauchy r.flow,
    fun _ _ _ => observe u s r k pm pp pq pg hr hs,
    fun _ _ _ => growth s.bound,core_mode u s r k hr hs⟩

/-- Full linear conclusion for any admissible wall with positive parameters. -/
theorem stable (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) : Linear u := by
  intro γ ρ σ pg hr hs
  obtain ⟨s,⟨r⟩⟩ := dynamic u pm pp pq γ ρ σ pg hr hs
  obtain ⟨k⟩ := labels_exist u s pm pg
  exact ⟨s,r,k,dynamics u s r k pm pp pq pg hr hs⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
