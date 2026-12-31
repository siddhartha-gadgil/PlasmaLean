/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryDiffPositive
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeActual

/-! # A momentum band uniformly transverse to a fixed normal -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

/-- A truncated band and the cost of discarding its complement on the bounded momentum set. -/
structure Band (n : Space) (R a : ℝ) (B : Set Space) : Prop where
  meas : MeasurableSet B
  bounded : Bornology.IsBounded B
  lower : ∃ κ > (0:ℝ), ∀ p ∈ B, κ ≤ ‖p‖ ∧ κ ≤ |⟪p,n⟫|
  discard : (∫ _ in closedBall (0:Space) R \ B, |a|) ≤ (0.0004:ℝ)

theorem band (n : Space) (hn : n ≠ 0) (R a : ℝ) : ∃ B, Band n R a B := by
  let S := closedBall (0:Space) R
  let good := fun k : ℝ => S ∩ {p : Space | k ≤ ‖p‖ ∧ k ≤ |⟪p,n⟫|}
  have m : MeasurableSet S := measurableSet_closedBall
  have q (k) : MeasurableSet (good k) :=
    m.inter ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_const (show Measurable (fun z : Space => |⟪z,n⟫|) by fun_prop)))
  have p : ∀ᵐ x : Space, ⟪n,x⟫ ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    refine Measure.addHaar_submodule volume (innerSL ℝ n).ker ?_
    intro h
    have j : n ∈ (innerSL ℝ n).ker := by rw [h]; trivial
    exact hn (inner_self_eq_zero.mp (show ⟪n,n⟫ = 0 from j))
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let F := fun k : ℝ => (S \ good k).indicator (fun _ => |a|)
  have l : Tendsto (fun k => ∫ p, F k p) (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (S.indicator fun _ => |a|)
      (Eventually.of_forall fun k =>
        (measurable_const.indicator (m.diff (q k))).aestronglyMeasurable)
      ?_ ((integrable_indicator_iff m).2 (integrable_const _)) ?_
    · apply Eventually.of_forall
      intro k
      refine ae_of_all _ fun z => ?_
      by_cases zs : z ∈ S
      · rw [indicator_of_mem zs]
        by_cases zg : z ∈ good k <;> simp [F,zs,zg]
      simp [F,zs]
    filter_upwards [p] with z h
    have nz : z ≠ 0 := fun w => h (by rw [w,inner_zero_right])
    have c : 0 < |⟪z,n⟫| := abs_pos.mpr (by rwa [real_inner_comm])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (lt_min (norm_pos_iff.mpr nz) c))] with k hk
    have r : k < min ‖z‖ |⟪z,n⟫| := hk
    exact (indicator_of_notMem (fun w : z ∈ S \ good k =>
      w.2 ⟨w.1,r.le.trans (min_le_left _ _),r.le.trans (min_le_right _ _)⟩) _).symm
  rw [integral_zero] at l
  obtain ⟨k,u,w⟩ := ((l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.0004))).and
    self_mem_nhdsWithin).exists
  refine ⟨good k,q k,(isBounded_closedBall (x:=(0:Space)) (r:=R)).subset
    inter_subset_left,⟨k,w,fun _ e => e.2⟩,?_⟩
  rw [← integral_indicator (m.diff (q k))]
  exact le_of_lt u

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
