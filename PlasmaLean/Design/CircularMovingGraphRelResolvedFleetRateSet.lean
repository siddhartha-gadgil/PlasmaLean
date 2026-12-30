/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetAccount

/-! # A common launch and threshold for a set of angular rate vectors -/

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

/-- A shared initial profile at fixed stopping radius and aperture. -/
def PerformanceOn (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C : ℝ) (rates : RateSet) : Prop :=
  ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∀ᶠ Λ in atTop,
    ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
    ∀ α : Fin 6 → ℝ, rates α →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d, Measured r y K C₁ ∧
        Onset.UniformElectricLaw d ∧ Performance r y (C*(w+14)) E B Z R

/-- Each tolerance precedes the length and launch, which precede the
choice of rates. Performance, payments and contacts use one solution. -/
def Combined (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C ρ H : ℝ) (rates : RateSet) : Prop :=
  ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop,
    ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
    ∀ α : Fin 6 → ℝ, rates α →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d, Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
