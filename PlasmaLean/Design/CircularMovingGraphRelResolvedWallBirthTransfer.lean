/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthProjection

/-! # Emission against spacetime tests is controlled by active electron occupation -/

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
namespace WallBirth
variable {a : Calibrated} {P : Parameters} {C L : ℝ} {u : Cell} {i : Fin 6}


variable {W D : Set Space} {s : SI.System W} {z : ℝ → Space → Cell}
    {T U : ℝ} {R : ℝ} {f : Species.Momentum → ℝ} {g : Space → ℝ}


variable {G : ℝ × Space → ℝ≥0∞} {K : ℝ}

theorem Inheritance.transfer (b : Inheritance s K) (d : Cuts.Regular D)
    (i : Fin 4) (T U : ℝ) (h : Measurable G) :
    (∫⁻ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s i T U) (signed s i)) ≤
      ENNReal.ofReal K * (∫⁻ z, G (z.1,z.2.1) ∂occupied D s 2 T U) := by
  rw [Gross.Tree.Kinetic.occupied,disintegrate d s i T U (signed_meas s i) h,
    disintegrate d s 2 T U (plasma_meas s 2) h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  have a := b i t x
  rw [sourceSlice,SI.phase,withDensity_apply _ MeasurableSet.univ,withDensity_apply _
    MeasurableSet.univ,setLIntegral_univ,setLIntegral_univ] at a
  rw [← mul_assoc]
  simp only [Gross.Tree.Kinetic.signed,Gross.Tree.Kinetic.plasma,Gross.Tree.density,Cuts.part,Pi.one_apply,one_mul]
  exact mul_le_mul_left a _

theorem Inheritance.created_le (b : Inheritance s K) (d : Cuts.Regular D)
    (i : Fin 4) (h : Measurable G) :
    (∫⁻ z, G (z.1,z.2.1) ∂created D s i) ≤
      ENNReal.ofReal K * (∫⁻ z, G (z.1,z.2.1) ∂occupied D s 2 0 10) :=
  b.transfer d i 0 10 h

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
