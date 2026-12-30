/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateRecorded

/-! # One physical device for the electric and magnetic delay estimates -/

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

/-- One wall and launch family with all electric polarizations and
reciprocal-scale return windows. The delay guarantee applies to the
same measured histories by Recorded.delays. -/
theorem realized_recrossing (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    Onset.Sensor.SharpSpan v ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧ DelayControl b W ∧
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      PolarizedFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  obtain ⟨v,wall,s⟩ := Onset.Sensor.active_device τ β pt pb
  obtain ⟨ρ,p,δ,q,g⟩ := ten_second_polarized s
  obtain ⟨δ',q',f⟩ := paired_interval v
  let W := thickening (min δ δ') (faces v)
  obtain ⟨u,J,M,S,fit,h⟩ :=
    g W (thickening_mono (min_le_left _ _) _) isOpen_thickening
      (self_subset_thickening (lt_min q q') _)
  refine ⟨v,wall,s,ρ,p,W,u,J,M,S,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy⟩ := v.zones c hc
  refine ⟨x,y,hx,hy,?_⟩
  intro ε pe
  obtain ⟨b,n,k⟩ := h x y pe
  exact ⟨b,n,f W (thickening_mono (min_le_right _ _) _) ε pe b,k⟩

end Removal
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
