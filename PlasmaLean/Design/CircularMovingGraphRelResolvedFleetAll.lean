/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetBox
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTen
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSupply

/-! # Full joint measurements with angular strengths selected after launch -/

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

/-- One aperture, two spatial scales and
one initial profile accommodate the entire nonnegative angular cone.
Even the high-rate contact prices are fixed before the choice of rates. -/
theorem ten_second_fleet_all (v : Device τ β) :
    ∃ ρ > (0:ℝ), ∃ δ > (0:ℝ), ∀ W ⊆ thickening δ (faces v), IsOpen W → faces v ⊆ W →
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → Ray.MatrixField,
      Fitted J W M S ∧
      ∀ {c : ℝ} (x : Zone v.a c 1) (y : Zone v.a c 0.9) {ε : ℝ}, 0 < ε →
      ∃ b : Family J x (chargeUnit ε) M 10, Covers b y ∧
      ∃ H > (0:ℝ),
      ∃ L₀ > b.Q, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
      ∃ K C₁ C : ℝ, 0 ≤ K ∧ 0 < C₁ ∧ 0 < C ∧
      Combined b y W S L hi K C₁ C ρ H (fun α => ∀ i, 0 ≤ α i) := by
  obtain ⟨ρ,p,δ,q,g⟩ := sites v
  obtain ⟨a,i,f⟩ := ten_second_performance_all Pulse.Retarded.Tilt.supplies v
  refine ⟨ρ,p,min δ a,lt_min q i,?_⟩
  intro W s o k
  have h := g W (s.trans (thickening_mono (min_le_left _ _) _))
  obtain ⟨u,J,M,S,c,n⟩ := f W (s.trans (thickening_mono (min_le_right _ _) _)) o k
  refine ⟨u,J,M,S,c,?_⟩
  intro c x y ε pe
  obtain ⟨b,e,j⟩ := n x y pe
  obtain ⟨H,pH,m⟩ := h.rapid b pe
  refine ⟨b,e,H,pH,?_⟩
  obtain ⟨L₀,z,w⟩ := j
  refine ⟨L₀,z,?_⟩
  intro L l F t hi
  obtain ⟨K,C₁,C,pK,p₁,pC,r⟩ := w L l F t hi
  exact ⟨K,C₁,C,pK,p₁,pC,lift h m pH e pe (z.trans_le l) t
    (rates:=(fun α => ∀ i, 0 ≤ α i)) (fun _ a => a) r⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
