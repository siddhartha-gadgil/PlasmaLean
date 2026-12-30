/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableContact

/-! # Local field bounds on arbitrary closed physical strips -/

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

namespace Occupation.Variable
open Gross.Tree.Kinetic Orbit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {ℓ a b₀ b₁ b₂ b₃ : ℝ}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {P : Measure Book}
    {E : Set Book} {s : Gross.Tree.Kinetic.State}

variable {F : ℝ × Space → ℝ}

variable {U V : ℝ × Space → Space}

theorem slab_inside (reg : Cuts.Regular D) (m : MeasurableSet A) :
    ∀ᵐ z ∂slab D A, z.2 ∈ A ∩ D :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (m.inter reg.op.measurableSet))

theorem closed_reference (reg : Cuts.Regular D) (m : IsClosed A)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    ∃ K, ∀ z ∈ A ∩ closure D, ‖B (ℓ⁻¹ • z)‖ ≤ K :=
  (reg.bd.isCompact_closure.inter_left m).exists_bound_of_continuousOn
    (c.mono inter_subset_left)

theorem closed_mismatch (reg : Cuts.Regular D) (m : IsClosed A) (y : SI.System W) (i : Fin 4)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Integrable (keep A (fun z => ‖Magnetic.mismatch B ℓ y i z‖)) (occupied D y i 0 10) := by
  refine (compact_mismatch reg (reg.bd.isCompact_closure.inter_left m) y i
    (c.mono inter_subset_left)).congr ?_
  filter_upwards [occupied_inside reg y i 0 10] with z b
  simp [keep,b.2.1]

theorem closed_error_lp (reg : Cuts.Regular D) (m : IsClosed A)
    (y : SI.System W) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    MemLp (error B ℓ y A) 2 (slab D A) := by
  have := finite_slab reg A
  obtain ⟨K,h⟩ := closed_reference reg m c
  obtain ⟨M,e⟩ := (electric y).bound
  obtain ⟨N,b⟩ := (magnetic y).bound
  refine MemLp.of_bound (error_meas y m.measurableSet c).aestronglyMeasurable
    (M + SI.light * (N + K)) ?_
  filter_upwards [slab_inside reg m.measurableSet] with z j
  rw [Real.norm_of_nonneg (error_nonneg _ _ _ _ _),error,reference,indicator_of_mem j.1]
  exact add_le_add (e z) <| mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (b z) (h _ ⟨j.1,subset_closure j.2⟩))) light_pos.le

theorem strip_regular (k : Collar B) {r : ℝ} (h : r < k.δ) (ℓ : ℝ) :
    IsClosed {x : Space | ℓ⁻¹ • x ∈ k.strip r} ∧
    ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) {x : Space | ℓ⁻¹ • x ∈ k.strip r} := by
  have c : Continuous (fun x : Space => ℓ⁻¹ • x) := by fun_prop
  exact ⟨(Magnetic.strip_closed k r).preimage c,
    k.field.comp c.continuousOn (fun _ u => k.strip_subset h u)⟩

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
