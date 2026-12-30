/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthMap

/-! # Real-valued tests of the spacetime production and removal marginals -/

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


theorem Balance.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : Balance s) (d : Cuts.Regular D) (T U : ℝ) {G : ℝ × Space → E} (h : Measurable G) :
    (∫ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U)
      (signed s 2)) =
    (∫ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s 2 T U)
      (-signed s 2)) := by
  exact (integral_map eventPoint_meas.aemeasurable h.aestronglyMeasurable).symm.trans
    ((congrArg (fun μ => ∫ x, G x ∂μ) (b.map_eq d T U)).trans
      (integral_map eventPoint_meas.aemeasurable h.aestronglyMeasurable))

theorem Inheritance.integral {K : ℝ} (b : Inheritance s K) (d : Cuts.Regular D) (k : 0 ≤ K)
    (i : Fin 4) (T U : ℝ) {G : ℝ × Space → ℝ} (h : Measurable G) (p : ∀ z, 0 ≤ G z)
    (m : Integrable (fun z => G (z.1,z.2.1)) (occupied D s 2 T U)) :
    (∫ z, G (z.1,z.2.1) ∂Gross.Tree.Kinetic.weight (Gross.Tree.Kinetic.box D s i T U)
      (signed s i)) ≤ K * (∫ z, G (z.1,z.2.1) ∂occupied D s 2 T U) := by
  have e : Integrable G ((occupied D s 2 T U).map eventPoint) :=
    (integrable_map_measure h.aestronglyMeasurable eventPoint_meas.aemeasurable).mpr m
  have r := integral_mono_measure (b.map_le d i T U) (ae_of_all _ p)
    (e.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal k,smul_eq_mul,
    integral_map eventPoint_meas.aemeasurable h.aestronglyMeasurable,
    integral_map eventPoint_meas.aemeasurable h.aestronglyMeasurable] at r
  exact r

end WallBirth
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
