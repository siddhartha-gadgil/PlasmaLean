/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetPrice

/-! # One measured record with contact and energy bounds -/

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

/-- All four thermal laws, with exactly the same observation domain and
histories at the two marked tori, every monitored sphere, and the union
of the pressure interfaces. The torus constant is fixed before the
momentum aperture, the interface constant after the layer width. -/
structure Reach (r : Measurement d) (H : ℝ) (X : InterfacePrice) (l frac joules : ℝ) : Prop where
  sizes : Rapid.Devices b W H w Λ
  paths : ∃ D, r.ExitControl D l frac ∧ ∃ Q, r.ContactSurvey D l frac joules Q ∧
    Both v (SI.light*Λ) frac Q ∧ Rapid.Rates v (SI.light*Λ) H α Q ∧
    Interface.Summary v Q (SI.light*Λ) frac ∧
    X.Check v Q (SI.light*Λ) α

theorem Reach.rapid (q : Reach r H X l frac joules) : Rapid.Survey r H l frac joules := by
  obtain ⟨D,h,Q,g,f,m,_⟩ := q.paths
  exact ⟨q.sizes,D,h,Q,g,f,m⟩

/-- Every reading in this record belongs to one solution, for the
specified angular coefficients at one common initial profile. -/
structure Fleet (r : Measurement d) (y : Zone v.a c 0.9)
    (K C₁ C E B Z R ρ H : ℝ) (X : InterfacePrice) (ζ l joules frac : ℝ) : Prop where
  measured : Measured r y K C₁
  onset : Onset.UniformElectricLaw d
  performance : Performance r y (C*(w+14)) E B Z R
  production : Production b y hi r.cells Λ (C₁*(w+13)*Λ^2)
  ledger : Pair.Ledger r ζ
  crossings : r.Survey l 0.01 joules
  contacts : Reach r H X l frac joules
  inner : r.Bill (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ))
  outer : r.Bill (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ))
  heat : ∀ Δ > (0:ℝ), Stored r (installation v ρ Λ) Δ ∧ Expense r (installation v ρ Λ) Δ

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
