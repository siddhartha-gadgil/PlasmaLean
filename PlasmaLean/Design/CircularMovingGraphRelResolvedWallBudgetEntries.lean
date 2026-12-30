/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallBirthTransfer
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMeasured

/-! # Counting initial and positively created phase records -/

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

theorem created_finite (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    IsFiniteMeasure (created D s i) :=
  isFiniteMeasure_withDensity_ofReal (signed_int d s i 0 10).hasFiniteIntegral

theorem entries (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    (incoming D s i 0 10).real univ =
      (Gross.Tree.Kinetic.sample D s i 0).real univ + (created D s i).real univ := by
  have := sample_finite d s i 0
  have := created_finite d s i
  change (Gross.Tree.Kinetic.sample D s i 0 + created D s i).real univ = _
  rw [Measure.real, add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

theorem records (p : Process D s i P) : P univ = incoming D s i 0 10 univ := by
  have a : P.map (fun z => z first) = incoming D s i 0 10 := p.entries
  rw [← a,Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,preimage_univ]

theorem created_bound {K : ℝ} (h : WallBirth.Inheritance s K)
    (d : Cuts.Regular D) (i : Fin 4) (k : 0 ≤ K) :
    (created D s i).real univ ≤ K * (occupied D s 2 0 10).real univ := by
  have := occupied_finite d s 2 0 10
  have a := h.created_le (G:=fun _ => 1) d i measurable_const
  simp only [lintegral_const,one_mul] at a
  have j := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) a
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal k] at j

theorem occupied_slice (p : Process D s i P) {t : ℝ} (u : t ∈ I) :
    Gross.Tree.Kinetic.snapshot D s i t univ = incoming D s i 0 10 univ := by
  have b := p.snapshot t u
  rw [← b,Measure.map_apply _ MeasurableSet.univ,preimage_univ,records p]
  exact (p.adapted ⟨t,u⟩).measurable.mono (available.le _) le_rfl

end WallBudget
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
