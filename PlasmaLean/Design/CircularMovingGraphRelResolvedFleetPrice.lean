/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticRapidTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableAllStrengths
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRapidFaces
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBoxTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularMeterLaw

/-! # Interface counts including the high angular regime on the same histories -/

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
    {K C₁ C E B Z R ρ H X ζ l joules frac : ℝ}

open Gross.Tree.Kinetic.Joint

/-- A rate-independent total price and two prices per measured population,
for the reference drift and the changing electromagnetic field. -/
structure InterfacePrice where
  total : ℝ
  pos : 0 < total
  drift : Fin 4 → PulseSpecies → ℝ
  field : Fin 4 → PulseSpecies → ℝ
  nonneg : ∀ i j, 0 ≤ drift i j ∧ 0 ≤ field i j

/-- One count per history even if it touches both pressure faces.
The same estimate allows all three nonempty denominators. -/
structure InterfacePrice.Check (X : InterfacePrice) (v : Device τ β)
    (Q : Fin 4 → Measure Book) (ℓ : ℝ) (α : Fin 6 → ℝ) : Prop where
  total : Interface.Summary v Q ℓ (X.total/ℓ)
  high : ∀ (i : Fin 4) (j : PulseSpecies), 1 ≤ α i.castSucc.castSucc →
    (Q i).real (Orbit.reaching (faces v) ℓ) / Interface.resident v Q ℓ j ≤
      Rapid.combinedPrice (X.drift i j) (X.field i j) (α i.castSucc.castSucc) /
        (ℓ * Gross.initial (Interface.seedCell v) j)

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
