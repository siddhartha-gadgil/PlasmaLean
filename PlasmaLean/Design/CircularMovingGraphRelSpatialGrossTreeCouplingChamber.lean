/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingFinite

/-! # Common compact support for a physical space-time slab -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}

/-- Spatial and momentum support on a fixed time interval. -/
def chamber (D : Set Space) (y : SI.System W) (i : Fin 4) (r s : ℝ) : Set State :=
  Icc r s ×ˢ closure D ×ˢ closedBall 0 (y.u i).R

/-- Regularity of the chosen device region ensures compactness of the chamber. -/
theorem compact (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    IsCompact (chamber D y i r s) :=
  isCompact_Icc.prod (d.bd.isCompact_closure.prod (isCompact_closedBall _ _))

/-- The base volume on phase space stays in the capped region. -/
theorem phase_inside (d : Regular D) (y : SI.System W) (i : Fin 4) :
    ∀ᵐ z ∂phaseBox D y i, z ∈ closure D ×ˢ closedBall 0 (y.u i).R := by
  apply (Measure.ae_prod_iff_ae_ae
    (isClosed_closure.measurableSet.prod measurableSet_closedBall)).mpr
  filter_upwards [ae_restrict_mem d.op.measurableSet] with x h
  filter_upwards [ae_restrict_mem measurableSet_ball] with p k
  exact ⟨subset_closure h,ball_subset_closedBall k⟩

/-- A sampled distribution keeps the same physical cutoff. -/
theorem sample_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (h : t ∈ Icc r s) :
    ∀ᵐ z ∂sample D y i t, z ∈ chamber D y i r s := by
  apply (ae_map_iff measurable_prodMk_left.aemeasurable (compact d y i r s).measurableSet).mpr
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [phase_inside d y i] with z k
  exact ⟨h,k⟩

/-- The space-time reference measure is supported on the closed chamber. -/
theorem box_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    ∀ᵐ z ∂box D y i r s, z ∈ chamber D y i r s := by
  have := phase_finite d y i
  apply (Measure.ae_prod_iff_ae_ae (compact d y i r s).measurableSet).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  filter_upwards [phase_inside d y i] with z k
  exact ⟨Ioc_subset_Icc_self h,k⟩

/-- Initial particles and phase births share the same slab support. -/
theorem incoming_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (l : r ≤ s) :
    ∀ᵐ z ∂incoming D y i r s, z ∈ chamber D y i r s :=
  ae_add_measure_iff.mpr ⟨sample_inside d y i (left_mem_Icc.mpr l),
    (withDensity_absolutelyContinuous _ _).ae_le (box_inside d y i r s)⟩

/-- Final particles and phase removals share the same slab support. -/
theorem outgoing_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (l : r ≤ s) :
    ∀ᵐ z ∂outgoing D y i r s, z ∈ chamber D y i r s :=
  ae_add_measure_iff.mpr ⟨sample_inside d y i (right_mem_Icc.mpr l),
    (withDensity_absolutelyContinuous _ _).ae_le (box_inside d y i r s)⟩

/-- Occupied states also remain in the slab. -/
theorem occupied_inside (d : Regular D) (y : SI.System W) (i : Fin 4) (r s : ℝ) :
    ∀ᵐ z ∂occupied D y i r s, z ∈ chamber D y i r s :=
  (withDensity_absolutelyContinuous _ _).ae_le (box_inside d y i r s)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
