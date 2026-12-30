/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumFamily

/-! # A realized device detecting the tritium time scale -/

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

/-- The direction is fixed before selecting the zone, spatial scales, the
surveys and the scattering rates. The lower and upper bounds concern
the initial interval of relative accuracy, allowing later re-entry. -/
theorem realized_tritium (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    Onset.Sensor.SharpSpan v ∧
    ∃ dir : Space, Onset.Tritium.EdgeDirection v dir ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      TritiumFamily dir b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  obtain ⟨v,wall,s,ρ,p,W,u,J,M,S,fit,zones⟩ := realized_polarized pt pb
  obtain ⟨dir,g⟩ := Onset.Tritium.edge_direction u
  refine ⟨v,wall,s,dir,g,ρ,p,W,u,J,M,S,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy,h⟩ := zones c hc
  refine ⟨x,y,hx,hy,?_⟩
  intro ε pe
  obtain ⟨b,q,Lₘ,l,Hₘ,k,H,m,L₀,r,f⟩ := h ε pe
  refine ⟨b,q,Lₘ,l,Hₘ,k,H,m,L₀,r,?_⟩
  intro L j F n hi
  obtain ⟨K,C₁,C,a₁,a₂,a₃,a₄⟩ := f L j F n hi
  exact ⟨K,C₁,C,a₁,a₂,a₃,a₄.tritium g⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
