/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableCalibrate

/-! # Disjoint entry and removal sides of the kinetic occupation law -/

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

def positiveSide (y : SI.System W) (i : Fin 4) :=
  {s : Gross.Tree.Kinetic.State | s.1 = 0 ∨ (s.1 ≠ 10 ∧ 0 < signed y i s)}

theorem positiveSide_meas (y : SI.System W) (i : Fin 4) : MeasurableSet (positiveSide y i) :=
  (measurableSet_eq_fun measurable_fst measurable_const).union
    ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (measurableSet_lt measurable_const (signed_meas y i)))

theorem avoids (D : Set Space) (y : SI.System W) (i : Fin 4) (t : ℝ) :
    ∀ᵐ s ∂Gross.Tree.Kinetic.box D y i 0 10, s.1 ≠ t :=
  by
    have u : ∀ᵐ x ∂volume, x ≠ t := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae u)

theorem enter_positive (D : Set Space) (y : SI.System W) (i : Fin 4) :
    ∀ᵐ s ∂incoming D y i 0 10, s ∈ positiveSide y i := by
  refine ae_add_measure_iff.mpr ⟨?_,?_⟩
  · apply (ae_map_iff measurable_prodMk_left.aemeasurable (positiveSide_meas y i)).mpr
    exact ae_of_all _ fun _ => Or.inl rfl
  apply (ae_withDensity_iff (signed_meas y i).ennreal_ofReal).mpr
  filter_upwards [avoids D y i 10] with s a b
  exact Or.inr ⟨a,ENNReal.ofReal_pos.mp (pos_of_ne_zero b)⟩

theorem exit_negative (D : Set Space) (y : SI.System W) (i : Fin 4) :
    ∀ᵐ s ∂outgoing D y i 0 10, s ∉ positiveSide y i := by
  refine ae_add_measure_iff.mpr ⟨?_,?_⟩
  · apply (ae_map_iff measurable_prodMk_left.aemeasurable (positiveSide_meas y i).compl).mpr
    filter_upwards with x
    norm_num [positiveSide]
  apply (ae_withDensity_iff (signed_meas y i).neg.ennreal_ofReal).mpr
  filter_upwards [avoids D y i 0] with s a b
  rintro (j|j)
  · exact a j
  have v : 0 < -signed y i s := ENNReal.ofReal_pos.mp (pos_of_ne_zero b)
  exact (neg_pos.mp v).not_ge j.2.le

end Occupation.Variable

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
