/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRate

/-! # Joint spatial and momentum estimate on all six components -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

def only (q : Point → ℝ) (z : Species.Phase) :=
  if z.2.1 = 5 then q (z.1,z.2.2) else 0

def join (U : Species.Phase → ℝ) (Q : Cloud) :=
  (Mild.marked Charged.slots).indicator U + only Q

theorem only_mem {q : Point → ℝ} (m : MemLp q 2 volume) (e : Measurable q) :
    MemLp (only q) 2 Species.ν := by
  have b : Measurable (only q) := by
    unfold only
    exact Measurable.ite
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton (5:Fin 6)))
      (e.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) measurable_const
  apply (memLp_two_iff_integrable_sq b.aestronglyMeasurable).mpr
  rw [← slot_mp.map_eq]
  apply (integrable_map_measure (b.pow_const 2).aestronglyMeasurable
    slot_mp.measurable.aemeasurable).mpr
  apply (m.integrable_sq.comp_snd (Measure.count : Measure (Fin 6))).mono'
    (((b.pow_const 2).comp slot_mp.measurable).aestronglyMeasurable)
  filter_upwards with z
  change ‖(if z.1 = 5 then q z.2 else (0:ℝ))^2‖ ≤ q z.2 ^2
  split
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa using sq_nonneg (q z.2)

theorem only_bound (U V : Cloud) :
    Bound (only (⇑U-⇑V)) (dist U V) := by
  have m := only_mem ((Lp.memLp U).sub (Lp.memLp V))
    ((Lp.stronglyMeasurable U).measurable.sub (Lp.stronglyMeasurable V).measurable)
  apply Bound.of_square m dist_nonneg
  rw [slot_square m,Finset.sum_eq_single (5 : Fin 6)]
  · rw [dist_eq_norm,square_integral]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub U V] with z h
    rw [h]
    simp [Angular.slot,only]
  · intro i _ v
    simp [Angular.slot,only,v]
  simp

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
