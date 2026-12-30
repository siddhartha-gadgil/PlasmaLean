/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumOverlap
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserveColdScale

/-! # A measured launch for all rates with both warm and cold regions -/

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

variable {δ : ℝ}

/-- One measured reference and a common physical set-up for all rates.
All occurrences of the profile and the survey parameters are shared. -/
structure Station (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (w Λ L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C E B Z R ρ H : ℝ) (X : InterfacePrice) (ζ l joules frac Lₘ Hₘ δ : ℝ) where
  d₀ : BalancedPulse b W S w Λ L F hi (fun _ t => (0:ℝ)/t^3)
  r₀ : Measurement d₀
  recorded : Recorded r₀ y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ
  off : Onset.Exposure.Off d₀ δ
  overlap : Onset.Exposure.Helium.Overlap d₀ r₀
  m : ℝ → ℝ
  c₁ : ℝ
  c₂ : ℝ
  lower : 0 < c₁
  upper : 0 < c₂
  polarized : Onset.Sensor.Polarized d₀ m c₂

  all : ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = d₀.profile ∧ ∃ r : Measurement d,
        Recorded r y K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ ∧
        Onset.CommonResponse d₀ m c₁ c₂ r ∧
        Onset.Validity d₀ (Onset.ceiling (C*(w+14)*Λ^2)) (Onset.areaCeiling b w Λ L C₁)
          c₁ (fun γ _ => m γ) r
  live : ∀ {rate : Fin 6 → ℝ → ℝ} (d : BalancedPulse b W S w Λ L F hi rate)
    (r : Measurement d), Onset.Exposure.Helium.Overlap d r

def StationFamily (b : Family J x (chargeUnit ε) M 10) (y : Zone v.a c 0.9)
    (W : Set Space) (S : ℝ → Ray.MatrixField) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (K C₁ C ρ H Lₘ Hₘ δ : ℝ) : Prop :=
  ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop, Nonempty (Station b y W S w Λ L hi K C₁ C E B Z R ρ H X
      ζ l joules frac Lₘ Hₘ δ)

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
