/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBudgetEntries

/-! # An SI force bound in terms of field energy and residence -/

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
namespace WallBudget
open Occupation.Variable Orbit
variable {W D : Set Space} {s : SI.System W} {i : Fin 4} {P : Measure Book}

open Occupation.Variable
/-- The spacetime integral of the SI field energy density times 2/ε₀. -/
def energy (D : Set Space) (s : SI.System W) : ℝ :=
  ∫ t in I, ∫ x in D, ‖s.E t x‖^2 + SI.light^2 * ‖s.B t x‖^2

theorem energy_eq (d : Cuts.Regular D) (s : SI.System W) :
    fieldIntegral 0 1 D s univ = energy D s := by
  have g := square_int (B:=0) (ℓ:=1) d isClosed_univ s continuousOn_const
  rw [fieldIntegral, Occupation.Variable.slab, integral_prod _ g]
  simp only [WallBudget.energy,fieldSquare,Occupation.Variable.reference,indicator_univ,Pi.zero_apply,sub_zero,univ_inter]

theorem zeroth (D : Set Space) (s : SI.System W) (i : Fin 4) :
    Occupation.Variable.total D s univ i 0 = (occupied D s i 0 10).real univ := by
  simp [Occupation.Variable.total,keep,Occupation.Variable.weighted]

theorem acceleration_int (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    Integrable (fun z => ‖lorentz s i z‖) (occupied D s i 0 10) :=
  (lorentz_int d s i).norm

theorem acceleration_occ (d : Cuts.Regular D) (i : Fin 4) {N : ℝ}
    (n : ∀ᵐ z ∂Occupation.Variable.slab D univ, number s i z ≤ N) :
    (∫ z, ‖lorentz s i z‖ ∂occupied D s i 0 10) ≤
      |Collar.coupling i| * Real.sqrt (2 * energy D s) *
        Real.sqrt (N * (occupied D s i 0 10).real univ) := by
  have g := exposure_energy (B:=0) (ℓ:=1) (V:=SI.light) d isClosed_univ s i
    continuousOn_const n (ae_of_all _ (fun z _ => SI.speed_le i z.2.2))
  rw [energy_eq d,zeroth,show speedFactor SI.light = 2 by
    rw [speedFactor,div_self light_pos.ne'];norm_num] at g
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left g (abs_nonneg _))
  rw [Occupation.Variable.exposure,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  change ‖(Collar.coupling i) • (s.E z.1 z.2.1 + cross (SI.speed i z.2.2) (s.B z.1 z.2.1))‖ = _
  rw [norm_smul,Real.norm_eq_abs]
  simp [keep,Magnetic.mismatch]

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
