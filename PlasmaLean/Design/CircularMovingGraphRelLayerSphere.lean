/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLayerTracefree
public import PlasmaLean.Design.CircularMovingGraphAngularSphere

/-! # The three-dimensional Cauchy moment of actual solid angle -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

namespace Layer


open Bath

def angular : Measure Space := solidAngle.map (Subtype.val : Direction → Space)

instance angular_finite : IsFiniteMeasure angular := by
  unfold angular
  infer_instance

theorem angular_radial : Radial angular (fun _ => 1) := by
  refine ⟨?_,⟨1,?_⟩,continuous_const,fun _ _ => rfl⟩
  · intro e
    have m : Measurable (Subtype.val : Direction → Space) := measurable_subtypeVal
    refine ⟨e.continuous.measurable,?_⟩
    have j : (e ∘ (Subtype.val : Direction → Space)) =
        (Subtype.val : Direction → Space) ∘ onDirections e := rfl
    rw [angular,Measure.map_map e.continuous.measurable m,j,
      ← Measure.map_map m (onDirections e).measurable,(preserves_solidAngle e).map_eq]
  apply (ae_map_iff (p:=fun u : Space => u ∈ closedBall (0:Space) 1)
    (μ:=solidAngle) measurable_subtypeVal.aemeasurable measurableSet_closedBall).mpr
  exact ae_of_all _ fun u => sphere_subset_closedBall u.2

theorem angle_moment (n : ℕ) :
    radiusMoment angular (fun _ => 1) n = solidAngle.real univ := by
  rw [radiusMoment,angular,integral_map measurable_subtypeVal.aemeasurable
    (by fun_prop : AEStronglyMeasurable _ _)]
  simp

theorem sphere_cauchy (a b x y : Space) :
    (∫ u : Direction, ⟪a,(u:Space)⟫ * ⟪b,(u:Space)⟫ * ⟪x,(u:Space)⟫ * ⟪y,(u:Space)⟫ ∂solidAngle) =
      solidAngle.real univ / 15 *
        (⟪a,b⟫ * ⟪x,y⟫ + ⟪a,x⟫ * ⟪b,y⟫ + ⟪a,y⟫ * ⟪b,x⟫) := by
  have j := angular_radial.cauchy a b x y
  rw [angle_moment,angular,integral_map measurable_subtypeVal.aemeasurable
    (by fun_prop : AEStronglyMeasurable _ _)] at j
  simpa only [one_mul] using j

end Layer

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
