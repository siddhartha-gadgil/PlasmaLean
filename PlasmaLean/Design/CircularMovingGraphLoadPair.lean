/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadPhysical

/-! # High Fourier modes for two displaced magnetic interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open CurvedFace

open CoilControl.SmoothBoundary

open scoped ContDiff


open Frequency CoilControl PhaseData


namespace Load

open GraphMetric
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {D : Set Space} {Y : Space → Space}
  {i j : CurvedFace} {U V : Plane → Plane} {K M A B : Plane → Space}


def High (K M A B D F : Plane → Space) :=
  ∀ J L : Label, Continuous J → Continuous L →
    ∃ (Z : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ) (h k : Label),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      (∀ r ∈ S, r ∈ Z → a r = 0) → (∀ r ∈ T, r ∈ Z → b r = 0) →
      ∀ {P Q R : Set Space} {X Y W : Space → Space},
      MeasurableSet P → MeasurableSet Q → MeasurableSet R →
      Side K M A h P X → Side K M B h Q Y →
      Side M K D k Q Y → Side M K F k R W →
      let H := energy P X + energy Q Y + energy R W + potential J h + potential L k
      modeMass S a + modeMass T b ≤ C * H ∧ 0 ≤ H

theorem pair_high (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range i.toTestFace.map) (range j.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    {D F : Plane → Space} (ck : ContDiff ℝ 1 K) (cm : ContDiff ℝ 1 M)
    (fr : FluxFrame K A B) (gr : FluxFrame M D F) : High K M A B D F := by
  intro J L cj cl
  obtain ⟨Z,C,pc,x⟩ := side_high reg fix off.symm mi mj ck fr cj
  obtain ⟨Z',C',pc',y⟩ := side_high reg fix off mj mi cm gr cl
  refine ⟨Z ∪ Z',C+C',by positivity,?_⟩
  intro S T a b h k rh rk zh zk P Q R X Y W mp mq mr sx sy ty tw H
  have l := x S a h rh (fun r hr low => zh r hr (Finset.mem_union_left _ low))
    (X := X) (Y := Y) (Ψ.continuous.measurable mp) (Ψ.continuous.measurable mq)
  have r := y T b k rk (fun r hr low => zk r hr (Finset.mem_union_right _ low))
    (X := Y) (Y := W) (Ψ.continuous.measurable mq) (Ψ.continuous.measurable mr)
  rw [image_preimage_eq _ Ψ.surjective,image_preimage_eq _ Ψ.surjective] at l r
  have u := l sx sy
  have v := r ty tw
  have pos (S : Finset FaceMode) (a : FaceMode → ℂ) : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
  have pu := nonneg_of_mul_nonneg_right ((pos S a).trans u) pc
  have pv := nonneg_of_mul_nonneg_right ((pos T b).trans v) pc'
  have en (P : Set Space) (X : Space → Space) : 0 ≤ energy P X :=
    integral_nonneg fun _ => sq_nonneg _
  have t := add_le_add (u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pc'.le) pu))
    (v.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left pc.le) pv))
  rw [← mul_add] at t
  unfold H
  constructor
  · exact t.trans (mul_le_mul_of_nonneg_left (by linarith [en P X,en R W]) (by positivity))
  · linarith [en P X,en R W]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
