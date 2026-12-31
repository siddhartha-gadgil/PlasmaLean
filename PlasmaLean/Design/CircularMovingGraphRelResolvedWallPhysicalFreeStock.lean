/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeForce
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeInitial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteCounts

/-! # Rate-uniform all-space inventory up to the physical gate -/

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

variable {K : ℝ} {d : Loaded b W S w Λ}
    {D U : Set Space} {i : Fin 4} {E P : Measure Book}

namespace Physical
variable (r : Physical d L hi α K)

theorem inventory (i : Fin 4) :
    Integrable ((r.system.u i).number 0) ∧
      (∫ a, (r.system.u i).number 0 a) = Setup.particles r.cells i.castSucc.castSucc := by
  have h : (r.system.u i).number 0 =
      fun a => 10^20 * rawCount (Operation.restore r.cells 0 a) i.castSucc.castSucc :=
    funext (Operation.number r.thermal i 0)
  rw [h]
  exact ⟨d.measured r.traces _,rfl⟩

/-- The auxiliary observation region captures the complete initial
inventory. This uses only the spatial support of the free pulse. -/
theorem stock (i : Fin 4) :
    (Gross.Tree.Kinetic.sample (domain b.R Λ) r.system i 0).real univ =
      Setup.particles r.cells i.castSucc.castSucc := by
  rw [sample_real _ _ _ (r.inventory i).1.integrableOn,← (r.inventory i).2]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro a e
  have u := r.vacant 0 (a:=a) (fun h => e (closedBall_subset_ball (lt_add_one _) h)) i
  rw [SI.phase_number,u]
  simp

/-- Restricting the initial count to any smaller observation sets can
only lower it. -/
theorem stock_le (D : Set Space) (i : Fin 4) :
    (Gross.Tree.Kinetic.sample D r.system i 0).real univ ≤
      Setup.particles r.cells i.castSucc.castSucc := by
  rw [sample_real _ _ _ (r.inventory i).1.integrableOn,← (r.inventory i).2]
  exact setIntegral_le_integral (r.inventory i).1
    (ae_of_all _ (fun a => number_nonneg r.system i (0,a)))

/-- Include entries created by the physical reaction and reset terms. -/
theorem incoming_le (a : Cuts.Regular D)
    (e : Process D r.system 2 E) (i : Fin 4) :
    (incoming D r.system i 0 10).real univ ≤ entries b S w Λ i := by
  have p := (WallBirth.bound_pos b.P).le
  refine (WallBudget.population r.gate.1 r.gate.2 a e i p).trans ?_
  have h := (r.stock_le D i).trans_eq (d.shares r.traces i)
  have j := (r.stock_le D 2).trans_eq (d.count_eq r.traces)
  refine (add_le_add h (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 10)) p)).trans_eq ?_
  unfold entries
  ring

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
