/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularModes

/-! # Closure under summation, radial weights and momentum scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


theorem average_add (θ : ℝ) (f g : Space → ℝ) (p : Space) :
    average θ (f+g) p = average θ f p + average θ g p := by
  simp only [average,Pi.add_apply,Finset.sum_add_distrib,add_div]

theorem part_add (k : Mode) (f g : Space → ℝ) :
    part k (f+g) = part k f + part k g := by
  funext p
  cases k <;> simp only [part,mean,cross,odd,average_add,Pi.add_apply] <;> ring

theorem Pure.add (a : Pure k f) (b : Pure k g) : Pure k (f+g) := by
  constructor
  · simp only [Pi.add_apply,a.even_odd,b.even_odd,mul_add,implies_true]
  intro θ p
  rw [average_add,a.eigenvalue,b.eigenvalue,Pi.add_apply,mul_add]

theorem Split.add (a : Split f) (b : Split g) : Split (f+g) := by
  intro k
  rw [part_add]
  exact (a k).add (b k)

theorem split_zero : Split 0 := (pure_zero .scalar).split

theorem split_sum {ι : Type*} (A : Finset ι) (F : ι → Space → ℝ)
    (h : ∀ i, Split (F i)) : Split (∑ i ∈ A, F i) := by
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using split_zero
  | @insert i A n ih =>
    rw [Finset.sum_insert n]
    exact (h i).add ih

def Invariant (g : Space → ℝ) := ∀ p q : Space, ‖p‖ = ‖q‖ → g p = g q

theorem average_mul (h : Invariant g) (θ : ℝ) (f : Space → ℝ) (p : Space) :
    average θ (g*f) p = g p*average θ f p := by
  have z (j : Turn) := h (Bath.turn θ j p) p ((turnLinear θ j).norm_map p)
  simp only [average,Pi.mul_apply,z,← Finset.mul_sum,mul_div_assoc]

theorem part_mul (h : Invariant g) (k : Mode) (f : Space → ℝ) :
    part k (g*f) = g * part k f := by
  funext p
  cases k <;> simp only [part,mean,cross,odd,average_mul h,Pi.mul_apply,h _ _ (norm_neg p)] <;> ring

theorem Pure.weight (a : Pure k f) (h : Invariant g) : Pure k (g*f) := by
  constructor
  · intro p
    rw [Pi.mul_apply,h _ _ (norm_neg p),a.even_odd,Pi.mul_apply,mul_left_comm]
  intro θ p
  rw [average_mul h,a.eigenvalue,Pi.mul_apply,mul_left_comm]

theorem Split.weight (a : Split f) (h : Invariant g) : Split (g*f) := by
  intro k
  rw [part_mul h]
  exact (a k).weight h

def scale (l : ℝ) (f : Space → ℝ) (p : Space) := f (l • p)

theorem average_scale (l : ℝ) (θ : ℝ) (f : Space → ℝ) (p : Space) :
    average θ (scale l f) p = average θ f (l • p) := by
  have z (j : Turn) : l • Bath.turn θ j p = Bath.turn θ j (l • p) :=
    ((turnLinear θ j).map_smul l p).symm
  simp only [average,scale,z]

theorem part_scale (l : ℝ) (k : Mode) (f : Space → ℝ) :
    part k (scale l f) = scale l (part k f) := by
  funext p
  cases k <;> simp only [part,mean,cross,odd,average_scale,scale,smul_neg]

theorem Pure.scale (a : Pure k f) (l : ℝ) : Pure k (Angular.scale l f) := by
  constructor
  · intro p
    rw [Angular.scale,smul_neg,a.even_odd]; rfl
  intro θ p
  rw [average_scale,a.eigenvalue]; rfl

theorem Split.scale (a : Split f) (l : ℝ) : Split (Angular.scale l f) := by
  intro k
  rw [part_scale]
  exact (a k).scale l

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
