/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLoadPair
public import PlasmaLean.Design.CircularMovingGraphLoadPartial

/-! # High-frequency positivity for periodic continuously differentiable heights -/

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

theorem smooth_side (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    (ck : ContDiff ℝ 1 K) (fr : FluxFrame K A B) {J : Label} (cj : Continuous J) :
    ∃ (L : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S : Finset FaceMode) (h : Label),
      ContDiff ℝ 1 h → Periodic h → (∀ k ∈ L, loadCoeff h k = 0) →
      ∀ {D E : Set Space} {X Y : Space → Space}, MeasurableSet D → MeasurableSet E →
      Side K M A h (Ψ '' D) X → Side K M B h (Ψ '' E) Y →
      modeMass S (loadCoeff h) ≤ C * ((energy (Ψ '' D) X + energy (Ψ '' E) Y)/2 + potential J h) := by
  obtain ⟨P,pp,b⟩ := finite_distortion reg fix
  obtain ⟨U,V,frame,one,two⟩ := fr
  obtain ⟨L,C,pc,go⟩ := full_high off frame
    (show Continuous (fun q => (2*P) * J q) from continuous_const.mul cj)
  refine ⟨L,C*(2*P),by positivity,?_⟩
  intro S h ch ph z D E X Y md me sx sy
  have x := side_test reg mi mj ck one b md sx
  have y := side_test reg mi mj ck two b me sy
  have en (D : Set Space) (X : Space → Space) : 0 ≤ energy D X :=
    integral_nonneg fun _ => sq_nonneg _
  have mono {W : Plane → Plane} {u v : ℝ} (t : Test i j W h u) (le : u ≤ v) :
      Test i j W h v := fun f c k m => (t f c k m).trans
        (mul_le_mul_of_nonneg_right le (integral_nonneg fun _ => sq_nonneg _))
  have l := go S h _ ch ph z (mul_nonneg pp.le (add_nonneg (en (Ψ '' D) X) (en (Ψ '' E) Y)))
    (mono x (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (en _ _)) pp.le))
    (mono y (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (en _ _)) pp.le))
  have e : potential (fun q => 2*P * J q) h = (2*P)*potential J h := by
    unfold potential
    simp_rw [mul_assoc (2*P),integral_const_mul]
  rw [e] at l
  exact l.trans (le_of_eq (by ring))

def SmoothHigh (K M A B D F : Plane → Space) :=
  ∀ J L : Label, Continuous J → Continuous L →
    ∃ (Z : Finset FaceMode) (C : ℝ), 0 < C ∧
      ∀ (S T : Finset FaceMode) (h k : Label),
      ContDiff ℝ 1 h → Periodic h → ContDiff ℝ 1 k → Periodic k →
      (∀ r ∈ Z, loadCoeff h r = 0) → (∀ r ∈ Z, loadCoeff k r = 0) →
      ∀ {P Q R : Set Space} {X Y W : Space → Space},
      MeasurableSet P → MeasurableSet Q → MeasurableSet R →
      Side K M A h P X → Side K M B h Q Y →
      Side M K D k Q Y → Side M K F k R W →
      let H := energy P X + energy Q Y + energy R W + potential J h + potential L k
      modeMass S (loadCoeff h) + modeMass T (loadCoeff k) ≤ C * H ∧ 0 ≤ H

theorem smooth_pair (reg : RegularMove Ψ) {R : ℝ}
    (fix : EqOn Ψ id (ball (0 : Space) R)ᶜ)
    (off : Disjoint (range i.toTestFace.map) (range j.toTestFace.map))
    (mi : ∀ q, Ψ (i.toTestFace.map q) = K q)
    (mj : ∀ q, Ψ (j.toTestFace.map q) = M q)
    {D F : Plane → Space} (ck : ContDiff ℝ 1 K) (cm : ContDiff ℝ 1 M)
    (fr : FluxFrame K A B) (gr : FluxFrame M D F) : SmoothHigh K M A B D F := by
  intro J L cj cl
  obtain ⟨Z,C,pc,x⟩ := smooth_side reg fix off.symm mi mj ck fr cj
  obtain ⟨Z',C',pc',y⟩ := smooth_side reg fix off mj mi cm gr cl
  refine ⟨Z ∪ Z',C+C',by positivity,?_⟩
  intro S T h k ch ph cκ pk zh zk P Q R X Y W mp mq mr sx sy ty tw H
  have l := x S h ch ph (fun r low => zh r (Finset.mem_union_left _ low))
    (X := X) (Y := Y) (Ψ.continuous.measurable mp) (Ψ.continuous.measurable mq)
  have r := y T k cκ pk (fun r low => zk r (Finset.mem_union_right _ low))
    (X := Y) (Y := W) (Ψ.continuous.measurable mq) (Ψ.continuous.measurable mr)
  rw [image_preimage_eq _ Ψ.surjective,image_preimage_eq _ Ψ.surjective] at l r
  have u := l sx sy
  have v := r ty tw
  have pos (S : Finset FaceMode) (a : FaceMode → ℂ) : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
  have pu := nonneg_of_mul_nonneg_right ((pos S (loadCoeff h)).trans u) pc
  have pv := nonneg_of_mul_nonneg_right ((pos T (loadCoeff k)).trans v) pc'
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
