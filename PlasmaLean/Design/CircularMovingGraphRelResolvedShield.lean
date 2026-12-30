/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAgreement
public import PlasmaLean.Design.CircularMovingGraphRelResolvedBalancedTen
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonLaunch
public import PlasmaLean.Design.CircularMovingGraphRelOperationRegions

/-! # Separation of the measuring zones from both smoothed layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open PlanarCap

/-- Initial region where the stress correction or the current layer
may change the homogeneous comparison. All lengths are in kinetic units. -/
def modified (v : Device τ β) (W : Set Space) (w Λ : ℝ) :=
  closure (expand Λ W) ∪ cthickening w (expand Λ (faces v))

theorem modified_faces (pl : 0 < Λ) (W : Set Space) :
    frontier (scaledInner v.v Λ) ∪ frontier (scaledOuter v.v Λ) ⊆ modified v W w Λ := by
  rw [scaledInner,scaledOuter,Cuts.frontier_scale pl,Cuts.frontier_scale pl]
  intro z hz
  exact Or.inr (self_subset_cthickening _ hz)

theorem away_modified (h : a ∉ cthickening 13 (modified v W w Λ)) :
    ∀ x ∈ closedBall a 13,
      x ∉ expand Λ W ∧ x ∉ thickening w (expand Λ (faces v)) := by
  intro x hx
  have k : x ∉ modified v W w Λ := fun i =>
    h (mem_cthickening_of_dist_le _ x _ _ i (by rw [dist_comm]; exact mem_closedBall.mp hx))
  exact ⟨fun j => k (Or.inl (subset_closure j)),
    fun j => k (Or.inr (thickening_subset_cthickening _ _ j))⟩

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem match_off (y : Zone v.a c 0.9)
    (h : a ∉ cthickening 13 (modified v W w Λ)) :
    ∀ᵐ p ∂ν, p.1 ∈ ball a 12 → d.profile.data.total p =
      particles x y 1 (scaledInner v.v Λ) (scaledOuter v.v Λ) p := by
  filter_upwards [d.profile.data.law] with p i j
  have t := (away_modified h p.1 (ball_subset_closedBall
    (ball_subset_ball (by norm_num : (12:ℝ) ≤ 13) j))).1
  rw [i,d.initial.exact_off _ t,LaunchStress.step,particles]
  by_cases k : p.1 ∈ scaledInner v.v Λ
  · rw [ite_eq_left k,ite_eq_left (show Λ⁻¹ • p.1 ∈ inside v from k)]
  rw [ite_eq_right k,ite_eq_right (show Λ⁻¹ • p.1 ∉ inside v from k)]
  by_cases o : p.1 ∈ scaledOuter v.v Λ
  · rw [ite_eq_left o,ite_eq_left (show Λ⁻¹ • p.1 ∈ outsideRegion v from o),
      one_mul,Stability.Peak.distribution_fixed x y]
  rw [ite_eq_right o,ite_eq_right (show Λ⁻¹ • p.1 ∉ outsideRegion v from o)]
  simp [distribution]

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
