/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageBoth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageArea
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceFleet

/-! # One tuple of thermal histories for all passage observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}


variable {Lₘ Hₘ : ℝ}

structure Observations (r : Measurement d) (y : Zone v.a c 0.9)
    (K C₁ C E B Z R ρ H : ℝ) (X : InterfacePrice) (ζ l joules frac Lₘ Hₘ : ℝ) : Prop
    extends Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac where
  simultaneous : ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
    Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
    Interface.Summary v Q (SI.light*Λ) frac ∧
    X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ

theorem Fleet.observe (a : Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac)
    (p : 0 < Lₘ) (q : 0 < Hₘ) (s : Passage.Paired b W w Λ Lₘ Hₘ)
    (j : ∀ i, 0 ≤ α i) :
    Observations r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ := by
  obtain ⟨D,f,Q,h,n,u,z,e⟩ := a.contacts.paths
  obtain ⟨A,o⟩ := f.observed
  exact ⟨a,D,f,Q,h,n,u,z,e,s.sharp p q a.measured o
    (fun i => (h.laws i).elim fun _ k => k.toProcess) j a.crossings⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
