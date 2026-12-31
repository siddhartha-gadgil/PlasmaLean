/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalCount
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalField
public import PlasmaLean.Design.CircularMovingGraphRelResolvedConservation
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyWindow

/-! # The initial magnetic and six-species energy in the measured SI estimate -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

/-- Initial energy of the complete data in normalized units. The first
term includes the prescribed stationary winding. The second is the full
relativistic particle energy, including rest masses. -/
def initialEnergy (x : Zone v.a c 1) (J : Gaps u) (ε w Λ : ℝ) (S : ℝ → Ray.MatrixField) :=
  (∫ a, ‖LaunchStress.magnetic v w Λ a‖^2)/2 +
    ∫ a : Space, ∫ y, launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (a,y) *
      Rel.Collision.H (masses y.1) y.2 ∂Species.μ

/-- The magnetic embedding is isometric. -/
theorem magnetic_sq (a : Space) :
    ‖MaxwellGroup.magnetic a‖^2 = ‖a‖^2 := by
  simp [MaxwellGroup.magnetic,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]

/-- Exact relation of the kinetic launch field to its L² representative. -/
theorem total_zero (d : BalancedPulse b W S w Λ L F hi rate) :
    ‖total d 0‖^2 = ∫ a, ‖LaunchStress.magnetic v w Λ a‖^2 := by
  rw [total,MaxwellGroup.initial,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  apply integral_congr_ae
  have h := incident_mem v d.length
  filter_upwards [Lp.coeFn_add (field v d.width d.length) (coilState h),
    field_ae v d.width d.length,coil_ae h] with a l j k
  rw [l,Pi.add_apply,j,k,← map_add,magnetic_sq]
  rfl

/-- Identification at time zero with the measured six-species launch. -/
theorem energy_zero (r : Measurement d) :
    ‖total d 0‖^2/2 + Every.particle r.cells 0 = initialEnergy x J ε w Λ S := by
  rw [total_zero,initialEnergy,Every.particle]
  congr 1
  apply integral_congr_ae
  filter_upwards [d.origin_at_zero r.traces] with a e
  rw [← e]
  apply integral_congr_ae
  filter_upwards [d.origin_ae a] with y h
  rw [h]

/-- The exact energy balance bounds the total Maxwell state by the
initial data. The proof uses no pointwise small-field assumption. -/
theorem total_le (r : Measurement d) (ha : ∀ i, 0 ≤ α i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 10) :
    ‖total d t‖^2 ≤ 2 * initialEnergy x J ε w Λ S := by
  obtain ⟨h,j⟩ := (r.energy ha).window
  have m := (j (coilState h) (Or.inr rfl)).2 (show (0:ℝ) ∈ Icc 0 10 by simp) ht ht.1
  change ‖total d t‖^2/2 + Every.particle r.cells t ≤
    ‖total d 0‖^2/2 + Every.particle r.cells 0 at m
  rw [energy_zero r] at m
  linarith only [m,Every.particle_nonneg r.traces t]

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
