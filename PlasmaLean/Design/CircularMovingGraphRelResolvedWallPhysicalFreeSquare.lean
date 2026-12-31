/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFreeLaws
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareContact

/-! # Physical second moment with a single field ceiling -/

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

/-- This price uses only the ceiling fixed before varying the rates. -/
def capSquare (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ K : ℝ) (i : Fin 4) :=
  10 * entries b S w Λ i * (capForce ε K i)^2

namespace Physical
variable (r : Physical d L hi α K)

theorem residence (a : Cuts.Regular D) (q : Process D r.system i P)
    (e : Process D r.system 2 E) :
    (occupied D r.system i 0 10).real univ ≤ 10 * entries b S w Λ i :=
  (WallBudget.residence a q).trans (mul_le_mul_of_nonneg_left
    (r.incoming_le a e i) (by norm_num))

theorem paid (a : Cuts.Regular D) (q : Process D r.system i P)
    (e : Process D r.system 2 E) :
    WallDiffusion.SquareBudget D r.system i (entries b S w Λ i) (capSquare b S w Λ K i) := by
  have := occupied_finite a r.system i 0 10
  have m : Integrable (fun _ => (capForce ε K i)^2) (occupied D r.system i 0 10) :=
    integrable_const _
  have v (z) := pow_le_pow_left₀ (norm_nonneg _) (r.force_bound i z) 2
  have k : Integrable (fun z => ‖lorentz r.system i z‖^2) (occupied D r.system i 0 10) := by
    apply m.mono' ((lorentz_meas r.system i).norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (v z)
  refine ⟨r.incoming_le a e i,k,(integral_mono k m v).trans ?_⟩
  rw [integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (r.residence a q e) (sq_nonneg _)

end Physical

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
