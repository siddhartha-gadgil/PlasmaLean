/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSurvey
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageResolved

/-! # The common pulse carries visits and repeated passages on the same laws -/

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

theorem Observations.passage_counts
    (a : Observations r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ) : ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
    Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
    Interface.Summary v Q (SI.light*Λ) frac ∧
    X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ ∧
    Passage.Rice.Marked r Q := by
  obtain ⟨D,f,Q,h,n,u,z,e,g⟩ := a.simultaneous
  obtain ⟨A,o⟩ := f.observed
  exact ⟨D,f,Q,h,n,u,z,e,g,Passage.Rice.survey a.measured.preserved o h⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
