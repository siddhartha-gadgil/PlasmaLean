/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageLaunch

/-! # The two-sided contact and electric signal theorem -/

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

/-- A common launch for every nonnegative angular coefficient. The
positive constants bounding contact mass are fixed even before the
choice of momentum aperture. -/
theorem ten_second_sharp (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      SharpFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  obtain ⟨δ,q,f⟩ := Passage.paired v
  obtain ⟨ρ,p,δ',q',g⟩ := ten_second_calibrated v
  refine ⟨ρ,p,min δ δ',lt_min q q',?_⟩
  intro W h o j
  obtain ⟨u,J,M,S,z,a⟩ := g W (h.trans (thickening_mono (min_le_right _ _) _)) o j
  refine ⟨u,J,M,S,z,?_⟩
  intro c x y ε pe
  obtain ⟨b,n,H,m,L₀,r,t⟩ := a x y pe
  obtain ⟨Lₘ,l,Hₘ,d,e⟩ :=
    f W (h.trans (thickening_mono (min_le_left _ _) _)) ε pe b
  refine ⟨b,n,Lₘ,l,Hₘ,d,H,m,L₀,r,?_⟩
  intro L j F k hi
  obtain ⟨K,C₁,C,a₁,a₂,a₃,a₄⟩ := t L j F k hi
  exact ⟨K,C₁,C,a₁,a₂,a₃,a₄.sharpen l d e⟩

/-- The reference device itself exists for each choice of positive
current tolerance and wall parameter. -/
theorem realized_sharp (pt : 0 < τ) (pb : 0 < β) :
    ∃ v : Device τ β, CompleteWall v.a pulsePermeability β v.v v.H ∧
    ∃ ρ > (0:ℝ), ∃ W u, ∃ J : Gaps (v:=v) u, ∃ M S, Fitted J W M S ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone v.a c 1, ∃ y : Zone v.a c 0.9,
    Homogeneous x ∧ Homogeneous y ∧ ∀ ε > (0:ℝ),
    ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ Lₘ > (0:ℝ), ∃ Hₘ > (0:ℝ), ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      SharpFamily b y W S L hi K C₁ C ρ H Lₘ Hₘ := by
  obtain ⟨v,wall⟩ := device_with_transport τ β pt pb
  obtain ⟨ρ,p,δ,q,g⟩ := ten_second_sharp v
  let W := thickening δ (faces v)
  obtain ⟨u,J,M,S,fit,h⟩ :=
    g W Subset.rfl isOpen_thickening (self_subset_thickening q _)
  refine ⟨v,wall,ρ,p,W,u,J,M,S,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy⟩ := v.zones c hc
  refine ⟨x,y,hx,hy,?_⟩
  intro ε pe
  exact h x y pe

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
