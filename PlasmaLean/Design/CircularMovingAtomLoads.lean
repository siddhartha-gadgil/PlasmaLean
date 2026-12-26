/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingJetPair
public import PlasmaLean.Design.CircularMovingSmoothLoads
public import PlasmaLean.Design.CircularMovingOrbitMass

/-! # Smooth loads of individual physical modes -/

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


namespace Frequency


open scoped RealInnerProductSpace
open AmbientShift

/-- Half-order weight of one physical mode. -/
def atomWeight (k : Bool × FaceMode) := Real.sqrt (R k.2 0)

theorem atomWeight_nonneg (k) : 0 ≤ atomWeight k := Real.sqrt_nonneg _

theorem atomHeight_mass (s : ℕ) (side : Bool) (k : Bool × FaceMode) :
    ∃ (S : Finset FaceMode) (a : FaceMode → ℂ),
      (∀ q, facePoly S a q = (atomHeight s side k q : ℂ)) ∧ modeMass S a ≤ R k.2 0 := by
  obtain ⟨n,hn⟩ := mem_square k.2
  let j : TwoFaces (square n) := (k.1,⟨k.2,hn⟩)
  let z : TwoFaces (square n) → ℝ := Pi.single j 1
  have e : pairBuild s n z = atom s k.1 k.2 := pairBuild_single s n j
  have r : atomHeight s side k = realPoly (square n) (onFace z side) := by
    unfold atomHeight
    rw [← e]
    cases side <;> exact height_build s (square_symm n) z _
  refine ⟨square n,_,by rw [r]; exact realPoly_eq (square_symm n) _,?_⟩
  rw [real_modeMass (square_symm n)]
  have h := sum_faces z (fun q x => R q 0 * x ^ 2)
  have g : (∑ j, R j.2.val 0 * z j ^ 2) = R k.2 0 := by simp [z,j,Pi.single_apply]
  rw [← g,h]
  have p (b) : 0 ≤ ∑ q ∈ square n, R q 0 * onFace z b q ^ 2 :=
    Finset.sum_nonneg fun q _ => mul_nonneg (zero_le_one.trans (one_le q 0)) (sq_nonneg _)
  cases side
  · exact le_add_of_nonneg_right (p true)
  · exact le_add_of_nonneg_left (p false)

/-- The translated load on any incident side, uniformly over all modes. -/
theorem atom_loads {i j : CurvedFace} {U : Set Space} {F : ℝ → Space → Space}
    (r : RegularTangent i F) (weak : WeakCross i j U)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (s : ℕ) (side : Bool) :
    ∃ Z : (Bool × FaceMode) → ℝ → gradientSpace U, JetBound atomWeight Z ∧
      ∀ k t, t ∈ Ioo (-1 : ℝ) 1 → ∀ u : potentials,
        ⟪Z k t,testMap U u⟫ = shapeWork i (F t) (atomHeight s side k) (gradient u.val) := by
  obtain ⟨D,pD,get⟩ := r.smooth_loads weak off
  choose S a rep mass using atomHeight_mass s side
  choose Z smooth bound eval using fun k => get (S k) (a k) _ (rep k)
  refine ⟨Z,⟨smooth,fun n => ⟨D n,pD n,fun k => ?_⟩⟩,eval⟩
  exact (bound k n).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mass k)) (pD n))

theorem test_ext {U : Set Space} {x y : gradientSpace U}
    (e : ∀ u, ⟪x,testMap U u⟫ = ⟪y,testMap U u⟫) : x = y := by
  have h := (testMap_dense U).induction_on (p := fun z => ⟪x,z⟫ = ⟪y,z⟫)
    (x-y) (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) e
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [inner_sub_left,h,sub_self])

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
