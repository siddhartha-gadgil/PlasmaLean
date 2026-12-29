/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalCharge
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointOccupation

/-! # Integrability of the positive kinetic drift on the real lifetime -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

theorem regularity (d : Cuts.Regular D) (j : u ∈ tests y i) :
    Continuous u.1 ∧ Measurable u.2.1 ∧ Integrable u.2.1 (occupied D y i 0 10) := by
  induction j using Submodule.span_induction with
  | mem u h =>
    obtain ⟨α,φ,ψ,a,f,g,rfl⟩ := h
    exact ⟨tensor_cont y i a f g,tensor_meas y i a f g,tensor_int d y i a f g _ _⟩
  | zero => exact ⟨continuous_const,measurable_const,integrable_zero _ _ _⟩
  | add x y _ _ v w => exact ⟨v.1.add w.1,v.2.1.add w.2.1,v.2.2.add w.2.2⟩
  | smul c x _ v => exact ⟨continuous_const.smul v.1,measurable_const.smul v.2.1,
      v.2.2.smul c⟩


def gain (g : Gross.Tree.Kinetic.State → ℝ) (s : Gross.Tree.Kinetic.State) := max (g s) 0

theorem gain_meas (m : Measurable g) : Measurable (gain g) :=
  m.max measurable_const

theorem gain_nonneg (g : Gross.Tree.Kinetic.State → ℝ) (s : Gross.Tree.Kinetic.State) :
    0 ≤ gain g s := le_max_right _ _

theorem along_int (p : Gross.Tree.Kinetic.Process D y i P) (m : Measurable g)
    (k : Integrable g (occupied D y i 0 10)) :
    Integrable (along g 0 10) P := by
  obtain ⟨v,t⟩ := p.integrable g m k
  refine t.mono' (along_meas m _ _).aestronglyMeasurable ?_
  filter_upwards [v] with z h
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    (ae_of_all _ fun _ => norm_nonneg _) h.norm

theorem along_le (p : Gross.Tree.Kinetic.Process D y i P) (m : Measurable g)
    (k : Integrable g (occupied D y i 0 10)) (v : I) :
    along g 0 v ≤ᵐ[P] along (gain g) 0 10 := by
  filter_upwards [(p.integrable g m k).1] with z h
  have j : IntegrableOn (fun t => gain g (travel z t)) (lived z) := h.pos_part
  have q : Ioc 0 (v:ℝ) ∩ lived z ⊆ lived z := inter_subset_right
  refine (integral_mono (h.mono_set q)
    (j.mono_set q) (fun _ => le_max_left _ _)).trans ?_
  exact integral_mono_measure (Measure.restrict_mono
    (inter_subset_inter (Ioc_subset_Ioc le_rfl v.property.2) Subset.rfl) le_rfl)
    (ae_of_all _ fun _ => le_max_right _ _) (j.mono_set inter_subset_right)

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
