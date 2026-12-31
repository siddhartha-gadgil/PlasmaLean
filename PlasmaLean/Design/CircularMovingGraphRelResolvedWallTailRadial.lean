/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTailAction

/-! # Uniform pathwise bounds from radial test functions -/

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

/-- Count a record only once even if the threshold is reached several times. -/
def high (u : ℝ) := {z : Book | ∃ t ∈ Icc (z first).1 (z last).1, u ≤ ‖particleMomentum z t‖}

def large (u : ℝ) := {x : Gross.Tree.Kinetic.State | u < ‖x.2.2‖}

theorem large_meas (u : ℝ) : MeasurableSet (large u) :=
  measurableSet_lt measurable_const measurable_snd.snd.norm

theorem ends (p : Process D s i P) : ∀ᵐ z ∂P,
    Icc (z first).1 (z last).1 ⊆ I ∧ travel z 0 = z first := by
  filter_upwards [p.histories] with z h
  have l : z first ∈ chamber D s i 0 10 := by
    rw [← h.2.1 first]
    exact h.2.2.2.2.2.1 _ first.property
  have r : z last ∈ chamber D s i 0 10 := by
    rw [← h.2.1 last]
    exact h.2.2.2.2.2.1 _ last.property
  exact ⟨Icc_subset_Icc l.1.1 r.1.2,h.2.2.2.1 _ ⟨le_rfl,l.1.1⟩⟩

/-- The magnetic and angular terms vanish simultaneously for all radii. -/
theorem radial (p : Dynamics D s i P) : ∀ᵐ z ∂P, ∀ t ∈ I,
    ‖particleMomentum z t‖ - ‖(z first).2.2‖ ≤
      ∫ v in lived z, ‖electricForce s i (travel z v).1 (travel z v).2.1‖ := by
  have k (n : ℕ) := p.deterministic _ (Gross.Tree.Kinetic.radial_test s i (smoothing_pos n))
    (fun _ => by simp [Gross.Transition.Jet.bracket])
  filter_upwards [ends p.toProcess,ae_all_iff.mpr k] with z l j
  let f := fun v => ‖electricForce s i (travel z v).1 (travel z v).2.1‖
  have : IsFiniteMeasure (volume.restrict (lived z)) := by unfold lived; infer_instance
  have int : IntegrableOn f (lived z) := Integrable.of_bound
    ((electricForce_meas s i).comp (travel_meas z)).norm.aestronglyMeasurable (s.u i).M
    (ae_of_all _ fun _ => (Real.norm_of_nonneg (norm_nonneg _)).trans_le
      (electricForce_bound _ _ _ _))
  intro t ht
  refine le_of_tendsto ((shell_limit (particleMomentum z t)).sub (shell_limit (z first).2.2))
    (Eventually.of_forall fun n => ?_)
  have e := (j n).2 0 (by norm_num [I]) t ht ht.1
  rw [l.2] at e
  refine e.trans_le ?_
  have sub : Ioc (0:ℝ) t ∩ lived z ⊆ lived z := inter_subset_right
  refine le_trans ?_ (setIntegral_mono_set int
    (ae_of_all _ fun _ => norm_nonneg _) (s:=Ioc (0:ℝ) t ∩ lived z) (Eventually.of_forall fun _ h => sub h))
  refine integral_mono ((j n).1.mono_set sub) (int.mono_set sub) ?_
  intro v
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Capped.speed_bound (smoothing_pos n) _))

theorem excursion (p : Dynamics D s i P) : ∀ᵐ z ∂P, ∀ t ∈ I,
    ‖particleMomentum z t‖ ≤ ‖(z first).2.2‖ + Real.sqrt (action s i z) := by
  filter_upwards [radial p,p.support] with z h e
  intro t ht
  rw [add_comm,← sub_le_iff_le_add]
  refine (h t ht).trans (le_of_sq_le_sq ?_ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (action_nonneg s i z)]
  exact action_cost s i z e

end WallTail
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
