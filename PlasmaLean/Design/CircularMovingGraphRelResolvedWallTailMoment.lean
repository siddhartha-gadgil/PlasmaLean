/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailSnapshots

/-! # Entry and residence second moments without a cutoff constant -/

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

/-- Squared magnitude in the momentum coordinates of the SI process. -/
def moment (z : Gross.Tree.Kinetic.State) := ‖z.2.2‖^2

theorem moment_meas : Measurable moment := measurable_snd.snd.norm.pow_const 2

theorem moment_bound {z : Gross.Tree.Kinetic.State} (m : z ∈ chamber D s i 0 10) :
    ‖moment z‖ ≤ (s.u i).R^2 := by
  rw [moment,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp m.2.2) _

theorem incoming_int (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    Integrable moment (incoming D s i 0 10) := by
  have := incoming_finite d s i 0 10
  exact Integrable.of_bound moment_meas.aestronglyMeasurable _
    ((incoming_inside d s i (show (0:ℝ) ≤ 10 by norm_num)).mono fun _ => moment_bound)

theorem moment_int (d : Cuts.Regular D) (s : SI.System W) (i : Fin 4) :
    Integrable moment (occupied D s i 0 10) := by
  have := occupied_finite d s i 0 10
  exact Integrable.of_bound moment_meas.aestronglyMeasurable _
    ((occupied_inside d s i 0 10).mono fun _ => moment_bound)

theorem entry_int (d : Cuts.Regular D) (p : Process D s i P) :
    Integrable (fun z => moment (z first)) P := by
  have j := incoming_int d s i
  rw [← p.entry_map] at j
  exact j.comp_measurable (measurable_pi_apply first)

theorem moment_path (p : Dynamics D s i P) : ∀ᵐ z ∂P, ∀ t ∈ I,
    moment (travel z t) ≤ 2 * (moment (z first) + action s i z) := by
  filter_upwards [excursion p] with z h
  intro t ht
  refine (pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2).trans ?_
  rw [moment]
  nlinarith only [sq_nonneg (‖(z first).2.2‖ - Real.sqrt (action s i z)),
    Real.sq_sqrt (action_nonneg s i z)]

theorem moment_slice (d : Cuts.Regular D) (p : Dynamics D s i P) {t : ℝ} (ht : t ∈ I) :
    (∫ x, moment x ∂Gross.Tree.Kinetic.sample D s i t) ≤
      2 * ((∫ x, moment x ∂incoming D s i 0 10) + expenditure D s i) := by
  have tm : Measurable (fun z => travel z t) :=
    Gross.Tree.Kinetic.recovered_meas.comp measurable_prodMk_right
  have j := entry_int d p.toProcess
  have a := action_int d p.toProcess
  rw [← p.active t ht,integral_map tm.aemeasurable moment_meas.aestronglyMeasurable,
    ← action_eq d p.toProcess,← p.entry_map,
    integral_map (measurable_pi_apply first).aemeasurable moment_meas.aestronglyMeasurable,
    ← integral_add j a,← integral_const_mul]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (((j.add a).const_mul 2).restrict) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae (moment_path p)] with z h
    exact h t ht
  exact setIntegral_le_integral ((j.add a).const_mul 2) (ae_of_all _ fun z =>
    mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (action_nonneg s i z)))

theorem moment_occupation (d : Cuts.Regular D) (p : Dynamics D s i P) :
    (∫ z, ‖z.2.2‖^2 ∂occupied D s i 0 10) ≤
      20 * ((∫ z, ‖z.2.2‖^2 ∂incoming D s i 0 10) + expenditure D s i) := by
  refine (slices_le d moment_meas (moment_int d s i) (fun _ t => moment_slice d p t)).trans_eq ?_
  rw [← mul_assoc]
  norm_num [moment]

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
