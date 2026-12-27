/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphFullGarding

/-! # The Gårding estimate for both interfaces -/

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

variable {i j : CurvedFace} {U V : Plane → Plane}


open GraphMetric
variable {Ψ : Space ≃ₜ Space} {K M A B : Map3}

private theorem normalize {a b C D u : ℝ} (pc : 0 < C) (h : a ≤ C*b + D*u) :
    a ≤ C * (b + D/C*u) := by
  rw [mul_add,← mul_assoc C (D/C),mul_div_cancel₀ _ pc.ne']
  exact h

def PairGarding (K M A B D F : Plane → Space) :=
  ∀ J L : Label, Continuous J → Continuous L →
    ∃ (Z : Finset FaceMode) (C G : ℝ), 0 < C ∧ 0 < G ∧
      ∀ (S T : Finset FaceMode) (h k : Label),
      ContDiff ℝ 1 h → Periodic h → ContDiff ℝ 1 k → Periodic k →
      ∀ {P Q R : Set Space} {X Y W : Space → Space},
      MeasurableSet P → MeasurableSet Q → MeasurableSet R →
      Side K M A h P X → Side K M B h Q Y →
      Side M K D k Q Y → Side M K F k R W →
      let H := energy P X + energy Q Y + energy R W + potential J h + potential L k
      modeMass S (loadCoeff h) + modeMass T (loadCoeff k) ≤
        C * (H + G * ∑ r ∈ Z, (‖loadCoeff h r‖^2 + ‖loadCoeff k r‖^2))

theorem pair_garding (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range i.toTestFace.map) (range j.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    {D F : Plane → Space} (ck : ContDiff ℝ 1 K) (cm : ContDiff ℝ 1 M)
    (fr : FluxFrame K A B) (gr : FluxFrame M D F) : PairGarding K M A B D F := by
  intro J L cj cl
  obtain ⟨Z,C,G,pc,pg,x⟩ := side_garding reg fix off.symm mi mj ck fr cj
  obtain ⟨Z',C',G',pc',pg',y⟩ := side_garding reg fix off mj mi cm gr cl
  refine ⟨Z ∪ Z',C+C',G/C+G'/C',by positivity,by positivity,?_⟩
  intro S T h k ch ph cκ pk P Q R X Y W mp mq mr sx sy ty tw H
  have l := x S h ch ph
    (X := X) (Y := Y) (Ψ.continuous.measurable mp) (Ψ.continuous.measurable mq)
  have r := y T k cκ pk
    (X := Y) (Y := W) (Ψ.continuous.measurable mq) (Ψ.continuous.measurable mr)
  rw [image_preimage_eq _ Ψ.surjective,image_preimage_eq _ Ψ.surjective] at l r
  have u := normalize pc (l sx sy)
  have v := normalize pc' (r ty tw)
  have pos (S : Finset FaceMode) (a : FaceMode → ℂ) : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
  have pu := nonneg_of_mul_nonneg_right ((pos S (loadCoeff h)).trans u) pc
  have pv := nonneg_of_mul_nonneg_right ((pos T (loadCoeff k)).trans v) pc'
  have en (P : Set Space) (X : Space → Space) : 0 ≤ energy P X :=
    integral_nonneg fun _ => sq_nonneg _
  have t := add_le_add (u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pc'.le) pu))
    (v.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left pc.le) pv))
  rw [← mul_add] at t
  apply t.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let w := ∑ r ∈ Z ∪ Z', (‖loadCoeff h r‖^2 + ‖loadCoeff k r‖^2)
  have lh : (∑ r ∈ Z, ‖loadCoeff h r‖^2) ≤ w := by
    unfold w
    rw [Finset.sum_add_distrib]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have lk : (∑ r ∈ Z', ‖loadCoeff k r‖^2) ≤ w := by
    unfold w
    rw [Finset.sum_add_distrib]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun _ _ _ => sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  unfold H
  rw [add_mul]
  have a := mul_le_mul_of_nonneg_left lh (div_pos pg pc).le
  have b := mul_le_mul_of_nonneg_left lk (div_pos pg' pc').le
  unfold w at a b
  linarith only [a,b,en P X,en R W]

end Load
end Persist
end PlasmaLean.Circular.Construction.Flow
