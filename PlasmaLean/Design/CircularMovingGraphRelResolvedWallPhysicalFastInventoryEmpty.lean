/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventorySlope
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOpeningLaw

/-! # No initial store in fast helium -/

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


namespace Inventory

variable {A : Set Space} {R K t : ℝ}

theorem empty_initial
    (o : Probe A (heat R)) (y : Isotropic d L hi Y) : o.op (Y 0) = 0 := by
  rw [o.apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod y.initial)] with z a
  apply integral_eq_zero_of_ae
  filter_upwards [a] with u g
  rw [g]
  by_cases p : u.1 = 4
  · have m : Angular.piece x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) .scalar u.1 z u.2 = 0 := by
      rw [p]
      exact Angular.part_zero (fun _ _ => rfl) _
    exact mul_eq_zero_of_left m _
  simp [heat,test,indicator,p]

theorem held_nonneg (h : Chamber d L hi) (y : Isotropic d L hi Y)
    (o : Probe A (heat R)) (p : t ∈ Icc (0:ℝ) 10) : 0 ≤ o.op (Y t) := by
  rw [o.apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod (h.bounds y p))] with z a
  apply integral_nonneg_of_ae
  filter_upwards [a] with u g
  exact mul_nonneg g.1.1 (indicator_nonneg (fun _ _ => shellK_nonneg ..) _)

theorem spin_absent {s : Preparation} (x : Zone s c 1) (e : ℝ) (j : Data)
    (α : Fin 6 → ℝ) (t : ℝ) (z p : Space) : spin x e j α t (z,4,p) = 0 := by
  unfold spin Angular.angular limitTrace Angular.evolve
  refine Finset.sum_eq_zero ?_
  intro k _
  exact mul_eq_zero_of_right _ (Angular.part_zero (fun _ _ => rfl) k)

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
