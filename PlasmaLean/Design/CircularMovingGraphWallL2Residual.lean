/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Gradient
public import PlasmaLean.Design.CircularMovingGraphWallL2Tangent

/-! # Uniform error in every closed test after Fourier truncation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y U V : Map3} {A B : Plane → Plane}
    {D : Set Space} {f g : Label} {E : ℝ}

def remainder (i : CurvedFace) (f : Label) (S : Finset FaceMode) :=
  i.loadHalf f - i.loadHalf (truncate i f S)

theorem remainder_lim (h : Half i f) : Tendsto (remainder i f) atTop (𝓝 0) := by
  unfold remainder
  simpa only [sub_self] using (cost_tendsto h).const_sub (i.loadHalf f)

/-- This error is uniform over *all* closed tests, including those
detecting nontrivial periods. -/
theorem residual (st : i.LoadStokes D) (near : range i.toTestFace.map ⊆ closure D)
    (h : Square f) (b : Half i f) {M : ℝ} (x : WallL2.SmallTangential i X M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (A : Space → Space), ClosedTest (closure D) A →
      (i.loadWork (truncate i f S) X A - i.loadWork f X A)^2 ≤
        C * remainder i f S * ∫ y in D, ‖A y‖^2 := by
  obtain ⟨K,p,w⟩ := WallL2.work st
  refine ⟨K*M^2,by positivity,?_⟩
  intro S A test
  have ca : Continuous (A ∘ i.toTestFace.map) := by
    obtain ⟨_,_,m,c,_⟩ := test
    exact c.continuousOn.comp_continuous i.ak.continuous (fun _ => m (near (mem_range_self _)))
  let a := fun q => ⟪X q,A (i.toTestFace.map q)⟫
  have c : Continuous a := x.cont.inner ca
  have t : Tendsto (fun T => i.loadWork (truncate i f T) X A)
      atTop (𝓝 (i.loadWork f X A)) := test_tendsto i h c
  refine le_of_tendsto_of_tendsto ((t.const_sub (i.loadWork (truncate i f S) X A)).pow 2)
    ((((cost_tendsto b).sub_const (i.loadHalf (truncate i f S))).const_mul (K*M^2)).mul_const _) ?_
  filter_upwards [eventually_ge_atTop S] with T ht
  have p : Periodic (truncate i f S - truncate i f T) := by
    have u := truncate_periodic i f S
    have v := truncate_periodic i f T
    exact ⟨fun q y => congrArg₂ (· - ·) (u.first q y) (v.first q y),
      fun q y => congrArg₂ (· - ·) (u.second q y) (v.second q y)⟩
  have eq : i.loadWork (truncate i f S - truncate i f T) X A =
      i.loadWork (truncate i f S) X A - i.loadWork (truncate i f T) X A := by
    unfold loadWork
    erw [← integral_sub (mul_int (truncate_mem i f S) c) (mul_int (truncate_mem i f T) c)]
    apply integral_congr_ae
    filter_upwards with q
    exact sub_mul _ _ _
  have e := w (f:=truncate i f S - truncate i f T) test ca ((truncate_smooth i f S).sub (truncate_smooth i f T)) p x
  rw [cost_increment i f ht,eq] at e
  exact e

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
