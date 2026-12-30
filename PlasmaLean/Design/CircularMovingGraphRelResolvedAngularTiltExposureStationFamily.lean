/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStationData

/-! # Station families with arbitrary additional scale conditions -/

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

theorem PolarizedFamily.station (h : PolarizedFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ)
    (o : ∀ {w Λ : ℝ} (d : BalancedPulse b W S w Λ L F hi (fun _ t => (0:ℝ)/t^3)),
      Onset.Exposure.Off d δ) :
    StationFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ := by
  unfold PolarizedFamily at h
  unfold StationFamily
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with w g pw
  obtain ⟨E,B,Z,R,X,f⟩ := g
  refine ⟨E,B,Z,R,X,?_⟩
  intro ζ z l t joules j frac u
  filter_upwards [f ζ z l t joules j frac u,Onset.Exposure.Helium.overlap b w pw] with Λ a m
  obtain ⟨profile,d₀,e,r₀,h₀,n,_,c₁,p₁,c₂,p₂,z₀,v⟩ := a
  refine ⟨⟨d₀,r₀,h₀,o d₀,m d₀ r₀,n,c₁,c₂,p₁,p₂,z₀,?_,fun d r => m d r⟩⟩
  intro α pos
  obtain ⟨d,h',r,k⟩ := v α pos
  exact ⟨d,h'.trans e.symm,r,k⟩

/-- Intersect the launch with further asymptotic conditions, without
changing the common device, family or measured parameters. -/
theorem StationFamily.with_property (h : StationFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ δ)
    {P : ℝ → ℝ → Prop} (p : ∀ᶠ w in atTop, ∀ᶠ Λ in atTop, P w Λ) :
    ∀ᶠ w in atTop, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ᶠ Λ in atTop, P w Λ ∧ Nonempty (Station b y W S w Λ L hi K C₁ C E B Z R ρ H X
      ζ l joules frac Lₘ Hₘ δ) := by
  unfold StationFamily at h
  filter_upwards [h,p] with w g q
  obtain ⟨E,B,Z,R,X,f⟩ := g
  exact ⟨E,B,Z,R,X,fun ζ z l t joules j frac u => q.and (f ζ z l t joules j frac u)⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
