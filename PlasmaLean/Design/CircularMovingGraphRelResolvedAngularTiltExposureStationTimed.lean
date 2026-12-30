/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStationRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumBandSign

/-! # The two sharp detector scales on a common realized family -/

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

variable (a : Station b y W S w Λ L hi K C₁ C E B Z R ρ H X ζ l joules frac Lₘ Hₘ δ)

open Onset.Exposure Onset.Exposure.Helium

/-- The finite test on the warm band and the duration estimates
for arbitrary measured solutions. The station itself supplies such
a solution at every rate. -/
structure Timed : Prop where
  open_set : IsOpen (Helium.band v w Λ)
  inside : Helium.band v w Λ ⊆ expand Λ v.W
  mesh : ∀ R : ℝ,
    ∃ N : ℕ, ∃ η ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioc (0:ℝ) 1, ∃ Y ≥ (2:ℝ),
      ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R → ξ 1 ≤ c*ξ 4 → Y ≤ ξ 4 →
      ∀ d : BalancedPulse b W S w Λ L F hi (Mixed.clock ξ), ∀ r : Measurement d,
      ∀ D : Set Space, MeasurableSet D → Helium.band v w Λ ⊆ D → D ⊆ expand Λ v.W →
      ∀ E : Space, ‖E‖ = 1 → MissSample (Onset.Sensor.measuredJoules d D E r) N (ξ 4) η
  durations : ∀ γ > (0:ℝ), ∀ R ≥ (0:ℝ),
    ∃ B > (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioo (0:ℝ) 1 ∧
    ∃ a₀ ∈ Ioc (0:ℝ) 1, ∀ ξ : Fin 6 → ℝ, (∀ i, 0 ≤ ξ i) → ξ 0 ≤ R → ξ 2 ≤ R →
    ∀ d' : BalancedPulse b W S w Λ L F hi (fun i t => ξ i / t^3), ∀ r : Measurement d',
      Windows a.d₀ r γ δ (Helium.band v w Λ) η a₀ B

theorem Station.timed (p : 0 < ε)
    (h : ∀ E : Space, ‖E‖ = 1 → SignOn a.d₀ (Helium.band v w Λ) E) : Timed a := by
  have k := fun E n => projected_growth a.d₀ p (Helium.band v w Λ) E (h E n)
  obtain ⟨o,j⟩ := band_inside a.d₀
  exact ⟨o,j,fun R => projected_sampling a.d₀ R _ k,fun _ q _ t =>
    simultaneous (α:=fun _ => 0) a.polarized a.r₀ (fun _ => le_rfl)
      p a.overlap a.off q t _ k⟩

theorem StationFamily.timed (h : StationFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ)
    (s : Onset.Sensor.SharpSpan v) (p : 0 < ε) :
    ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop, ∃ a : Station b y W S w Λ L hi K C₁ C E B Z R ρ H X
      ζ l joules frac Lₘ Hₘ δ, Timed a := by
  unfold StationFamily at h
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with w g pw
  obtain ⟨E,B,Z,R,X,f⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules j frac u
  filter_upwards [f ζ z l t joules j frac u,band_sign s b p w pw] with Λ a m
  obtain ⟨d⟩ := a
  exact ⟨d,d.timed p (m d.d₀ d.r₀)⟩

end Removal
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
