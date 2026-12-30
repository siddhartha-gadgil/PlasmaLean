/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableMagnetic

/-! # The spacetime field envelope on a compact magnetic strip -/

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

/-- Electric error in SI plus the speed-of-light bound times the
magnetic error. The reference is needed only on the strip. -/
def error (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (A : Set Space) (z : ℝ × Space) :=
  ‖y.E z.1 z.2‖ + SI.light * ‖y.B z.1 z.2 - reference B ℓ A z.2‖

theorem error_nonneg (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (A : Set Space)
    (z : ℝ × Space) : 0 ≤ error B ℓ y A z :=
  add_nonneg (norm_nonneg _) (mul_nonneg light_pos.le (norm_nonneg _))

theorem mismatch_le (B : Space → Space) (ℓ : ℝ) (y : SI.System W) (i : Fin 4)
    (s : Gross.Tree.Kinetic.State) (j : s.2.1 ∈ A) :
    ‖Magnetic.mismatch B ℓ y i s‖ ≤ error B ℓ y A (s.1,s.2.1) := by
  simp only [Magnetic.mismatch,error,reference,indicator_of_mem j]
  exact (norm_add_le _ _).trans <| add_le_add le_rfl <|
    (norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right (SI.speed_le _ _) (norm_nonneg _))

theorem error_meas (y : SI.System W) (m : MeasurableSet A)
    (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    Measurable (error B ℓ y A) :=
  (electric y).meas.norm.add
    (((magnetic y).meas.sub ((reference_meas m c).comp measurable_snd)).norm.const_mul SI.light)

theorem error_lp (reg : Cuts.Regular D) (j : IsCompact A)
    (y : SI.System W) (c : ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) A) :
    MemLp (error B ℓ y A) 2 (slab D A) := by
  have := finite_slab reg A
  obtain ⟨K,h⟩ := j.exists_bound_of_continuousOn c
  obtain ⟨M,e⟩ := (electric y).bound
  obtain ⟨N,b⟩ := (magnetic y).bound
  have v (x : Space) : ‖reference B ℓ A x‖ ≤ max K 0 := by
    by_cases l : x ∈ A
    · rw [reference,indicator_of_mem l]
      exact (h _ l).trans (le_max_left _ _)
    simp [reference,l]
  refine MemLp.of_bound (error_meas y j.measurableSet c).aestronglyMeasurable
    (M + SI.light * (N + max K 0)) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (error_nonneg _ _ _ _ _)]
  exact add_le_add (e z) <| mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (b z) (v z.2))) light_pos.le

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
