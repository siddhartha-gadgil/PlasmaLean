/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailRadial

/-! # Action averaged against the measured spatial density -/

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
namespace WallTail
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

/-- Squared electric field integrated over the pulse and the domain. -/
def electricEnergy (D : Set Space) (s : SI.System W) : ℝ :=
  ∫ z, ‖s.E z.1 z.2‖^2 ∂Occupation.Variable.slab D univ

/-- The same field integral weighted by the actual local number density. -/
def expenditure (D : Set Space) (s : SI.System W) (i : Fin 4) : ℝ :=
  10 * (Collar.coupling i)^2 * ∫ z, ‖s.E z.1 z.2‖^2 * number s i z ∂Occupation.Variable.slab D univ

theorem electric_integrable (d : Cuts.Regular D) (s : SI.System W) :
    Integrable (fun z => ‖s.E z.1 z.2‖^2) (Occupation.Variable.slab D univ) := by
  refine (square_int (B:=0) (ℓ:=1) d isClosed_univ s continuousOn_const).mono'
    ((Occupation.Variable.electric s).meas.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _),fieldSquare]
  exact le_add_of_nonneg_right (by positivity)

theorem electric_le (d : Cuts.Regular D) (s : SI.System W) :
    electricEnergy D s ≤ WallBudget.energy D s := by
  rw [← WallBudget.energy_eq d]
  apply integral_mono (electric_integrable d s) (square_int d isClosed_univ s continuousOn_const)
  exact fun _ => le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Exact expectation with no supremum in space or momentum. -/
theorem action_eq (d : Cuts.Regular D) (p : Process D s i P) :
    (∫ z, action s i z ∂P) = expenditure D s i := by
  have pullback : rate s i = fun z => (Collar.coupling i)^2 *
      Occupation.Variable.pull univ (fun x => ‖s.E x.1 x.2‖^2) z := by
    funext z
    rw [rate,electricForce,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    simp [Collar.coupling,
      Occupation.Variable.pull,keep]
  simp only [action,integral_const_mul]
  rw [p.mean d (rate_meas s i) (rate_int d s i),pullback,integral_const_mul,
    pull_integral d MeasurableSet.univ s i ((Occupation.Variable.electric s).meas.norm.pow_const 2)
      (fun _ => sq_nonneg _),expenditure,mul_assoc]

theorem expenditure_le (d : Cuts.Regular D) {N : ℝ}
    (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    expenditure D s i ≤ 10 * (Collar.coupling i)^2 * N * electricEnergy D s := by
  rw [expenditure,mul_assoc (10*(Collar.coupling i)^2),electricEnergy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (sq_nonneg _) (number_nonneg s i x)) ((electric_integrable d s).const_mul N)
  filter_upwards [n] with z h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (mul_comm _ _)

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
