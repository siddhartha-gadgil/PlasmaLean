/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import PlasmaLean.Design.CircularMovingNeumannSeries
public import PlasmaLean.Design.CircularMovingWeakNeumann

/-! # Bounded matrix fields as operators on the Neumann energy space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory
open scoped RealInnerProductSpace

abbrev ShapeCoefficient := BoundedContinuousFunction Space (Space →L[ℝ] Space)

namespace ShapeCoefficient
scoped instance (priority := high) : SeminormedAddCommGroup ShapeCoefficient :=
  (inferInstance : NormedAddCommGroup ShapeCoefficient).toSeminormedAddCommGroup
scoped instance (priority := high) : Module ℝ ShapeCoefficient :=
  (inferInstance : NormedSpace ℝ ShapeCoefficient).toModule

scoped instance (priority := high) : AddCommMonoid ShapeCoefficient :=
  (inferInstance : SeminormedAddCommGroup ShapeCoefficient).toAddCommGroup.toAddCommMonoid
scoped instance (priority := high) : TopologicalSpace ShapeCoefficient :=
  (inferInstance : SeminormedAddCommGroup ShapeCoefficient).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
end ShapeCoefficient
open scoped ShapeCoefficient

variable {D : Set Space}

theorem coefficient_mem (A : ShapeCoefficient) (v : ShellL2 D) :
    MemLp (fun x => A x (v x)) 2 (volume.restrict D) := by
  have ca : Continuous (fun p : (Space →L[ℝ] Space) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine MemLp.of_le_mul (c := ‖A‖) (Lp.memLp v)
    (ca.comp_aestronglyMeasurable (A.continuous.aestronglyMeasurable.prodMk
      (Lp.memLp v).aestronglyMeasurable)) ?_
  filter_upwards with x
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

def coefficientAct (A : ShapeCoefficient) (v : ShellL2 D) : ShellL2 D :=
  (coefficient_mem A v).toLp _

private theorem act_ae (A : ShapeCoefficient) (v : ShellL2 D) :
    ⇑(coefficientAct A v) =ᵐ[volume.restrict D] fun x => A x (v x) := (coefficient_mem A v).coeFn_toLp

def coefficientLinear (D : Set Space) : ShapeCoefficient →ₗ[ℝ] ShellL2 D →ₗ[ℝ] ShellL2 D where
  toFun A := {
    toFun := coefficientAct A
    map_add' := by
      intro v w
      apply Lp.ext
      filter_upwards [act_ae A (v+w),Lp.coeFn_add v w,Lp.coeFn_add (coefficientAct A v) (coefficientAct A w),
        act_ae A v,act_ae A w] with x h e a b c
      simp only [h,e,a,Pi.add_apply,b,c,map_add]
    map_smul' := by
      intro r v
      change coefficientAct A (r • v) = r • coefficientAct A v
      apply Lp.ext
      filter_upwards [act_ae A (r • v),Lp.coeFn_smul r v,Lp.coeFn_smul r (coefficientAct A v),
        act_ae A v] with x h e a b
      simp only [h,e,a,Pi.smul_apply,b,map_smul] }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro v
    change coefficientAct (A+B) v = coefficientAct A v + coefficientAct B v
    apply Lp.ext
    filter_upwards [act_ae (A+B) v,Lp.coeFn_add (coefficientAct A v) (coefficientAct B v),
      act_ae A v,act_ae B v] with x h e a b
    rw [h,e,Pi.add_apply,a,b]
    rfl
  map_smul' := by
    intro r A
    apply LinearMap.ext
    intro v
    change coefficientAct (r • A) v = r • coefficientAct A v
    apply Lp.ext
    filter_upwards [act_ae (r • A) v,Lp.coeFn_smul r (coefficientAct A v),act_ae A v] with x h e a
    rw [h,e,Pi.smul_apply,a]
    rfl

theorem coefficient_bound (A : ShapeCoefficient) (v : ShellL2 D) :
    ‖coefficientLinear D A v‖ ≤ 1 * ‖A‖ * ‖v‖ := by
  rw [one_mul]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [act_ae A v] with x h
  change ‖coefficientAct A v x‖ ≤ _
  rw [h]
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

def multiplier (D : Set Space) : ShapeCoefficient →L[ℝ] ShellL2 D →L[ℝ] ShellL2 D :=
  (coefficientLinear D).mkContinuous₂ 1 coefficient_bound

theorem multiplier_norm (D : Set Space) : ‖multiplier D‖ ≤ 1 :=
  (coefficientLinear D).mkContinuous₂_norm_le zero_le_one coefficient_bound

theorem multiplier_apply (A : ShapeCoefficient) (v : ShellL2 D) :
    ⇑(multiplier D A v) =ᵐ[volume.restrict D] fun x => A x (v x) := act_ae A v

theorem multiplier_apply_bound (A : ShapeCoefficient) (v : ShellL2 D) :
    ‖multiplier D A v‖ ≤ ‖A‖ * ‖v‖ := by
  simpa only [one_mul] using! coefficient_bound A v

end PlasmaLean.Circular.Construction.Flow.Persist
