/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceThermal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerDevice

/-! # Mean returns, passage tails and kinetic heat on the same histories -/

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

open Passage.Rice

theorem Observations.return_statistics (p : 0 < Lₘ) (q : 0 < Hₘ)
    (a : Observations r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ) :
    ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
    Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
    Interface.Summary v Q (SI.light*Λ) frac ∧
    X.Check v Q (SI.light*Λ) α ∧ Passage.Sharp r Q Lₘ Hₘ ∧
    Passage.Rice.Marked r Q ∧ Passage.Rice.Thermal (v:=v) x α Q (SI.light*Λ) Lₘ Hₘ ∧
    let ℓ := SI.light * Λ
    Tally.Law r (Gross.region (core v.pair.R v.pair.z) ℓ) (ℓ • torusMap v.pair.R v.pair.z) Q ∧
    Tally.Law r (Gross.region (core v.pair.S v.pair.w) ℓ) (ℓ • torusMap v.pair.S v.pair.w) Q := by
  obtain ⟨D,f,Q,h,n,u,z,e,g,b⟩ := a.passage_counts
  obtain ⟨A,o⟩ := f.observed
  have j (i : Fin 4) : Gross.Tree.Kinetic.Dynamics D r.system i (Q i) :=
    (h.laws i).elim fun _ t => t.toDynamics
  exact ⟨D,f,Q,h,n,u,z,e,g,b,thermal a.measured.preserved p q (fun i => (j i).toProcess) g b,
    Tally.device r a.measured.preserved o j⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
