/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlankPaired
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateRecorded

/-! # One path law for both one-way tails, mean waits and fixed quantiles -/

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

open Passage.Rice.Encounter

/-- Choose the delay constants before either physical scale or the rates. -/
def DirectedControl (b : Family J x (chargeUnit ε) M 10) (W : Set Space) : Prop :=
  ∃ T > (1:ℝ), ∃ C > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1,
    ∀ w : ℝ, ∀ᶠ Λ in atTop, DirectedAt b W w Λ T C δ

theorem Recorded.directed_times {T D₁ δ a b₀ η : ℝ}
    (h : Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ)
    (u : DirectedAt b W w Λ T D₁ δ)
    (q : FractionAt b W w Λ a b₀ η) (p : ∀ i, 0 ≤ α i) :
    ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
      Orbit.Magnetic.Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
      Interface.Summary v Q (SI.light*Λ) frac ∧
      X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ ∧
      Passage.Rice.Marked r Q ∧
      PairedFractions (v:=v) x Q α (SI.light*Λ) a b₀ η ∧
      BothDirected x v Q α (SI.light*Λ) T D₁ δ := by
  obtain ⟨D,e,Q,t,j,k,l,m,o,w⟩ := h.counts
  obtain ⟨A,z⟩ := e.observed
  have g : ∀ i, Gross.Tree.Kinetic.Dynamics D r.system i (Q i) :=
    fun i => (t.laws i).elim fun _ s => s.toDynamics
  exact ⟨D,e,Q,t,j,k,l,m,o,w,q h.measured z g p,u h.measured z g p⟩

end Removal
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
