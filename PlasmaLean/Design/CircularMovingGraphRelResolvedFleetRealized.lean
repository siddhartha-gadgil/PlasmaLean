/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetAll

/-! # A common finite launch and device with all angular strengths -/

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

/-- A reference winding and the matched transition geometry are chosen before
the reaction coefficient. For each calibration, the error budgets and the
desired lower scales, one launch carries all six angular strength parameters.
Only the pulse and its readings need be chosen after the strengths. -/
theorem realized_all (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
    ∃ H > (0:ℝ), ∃ L > b.Q, ∃ F ≥ L, ∃ hi : Rel.Collision.A+7000 ≤ F,
    ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
    ∀ w₀ : ℝ, ∃ w > w₀, ∃ E B Z R : ℝ, ∃ X : InterfacePrice,
    ∀ ζ > (0:ℝ), ∀ l > (0:ℝ), ∀ joules > (0:ℝ), ∀ frac > (0:ℝ),
    ∀ Λ₀ : ℝ, ∃ Λ > Λ₀,
    ∃ a : Profile J x (chargeUnit ε) w Λ b.Rₘ b.C b.K b.D (S (w/Λ)),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∃ d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3),
      d.profile = a ∧ ∃ r : Measurement d, Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac := by
  obtain ⟨v,wall⟩ := device_with_transport τ β pt pb
  obtain ⟨ρ,p,δ,q,g⟩ := ten_second_fleet_all v
  let W := thickening δ (faces v)
  obtain ⟨u,J,M,S,fit,h⟩ :=
    g W Subset.rfl isOpen_thickening (self_subset_thickening q _)
  refine ⟨v,wall,ρ,p,W,u,J,M,S,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy⟩ := v.zones c hc
  refine ⟨x,y,hx,hy,?_⟩
  intro ε pe
  obtain ⟨b,cover,H,hH,L,hL,j⟩ := h x y pe
  let F := max L (Rel.Collision.A+7000)
  have hi : Rel.Collision.A+7000 ≤ F := le_max_right _ _
  obtain ⟨K,C₁,C,pK,p₁,pC,m⟩ := j L le_rfl F (le_max_left _ _) hi
  refine ⟨b,cover,H,hH,L,hL,F,le_max_left _ _,hi,K,C₁,C,pK,p₁,pC,?_⟩
  intro w₀
  obtain ⟨w,pw,E,B,Z,R,X,t⟩ := ((eventually_gt_atTop w₀).and m).exists
  refine ⟨w,pw,E,B,Z,R,X,?_⟩
  intro ζ hz l hl joules hj frac hf Λ₀
  exact ((eventually_gt_atTop Λ₀).and (t ζ hz l hl joules hj frac hf)).exists

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
