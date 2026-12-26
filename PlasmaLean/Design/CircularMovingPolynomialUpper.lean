/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWorkBound
public import PlasmaLean.Design.CircularMovingPolynomialCoercivity

/-! # Upper half-order energy estimate for real trigonometric heights -/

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

private theorem off_flux {f : Space → ℝ} (i : CurvedFace)
    (van : ∀ q, f (i.toTestFace.map q) = 0) (Y : Space → Space) (e : Space) :
    (∫ q, flux i (fun y => f y • cross (Y y) e) q ∂cellMeasure) = 0 := by
  simp [SmoothBoundary.flux,van]

private theorem mass_pos (S : Finset FaceMode) (a : FaceMode → ℂ) : 0 ≤ modeMass S a :=
  Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (Frequency.one_le k 0)) (sq_nonneg _)

/-- Both constant and oscillatory modes have a uniform upper energy estimate. -/
theorem polynomial_upper (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
      (h k : Label) (v : ShapeDerivative i o h k),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      totalEnergy v v ≤ C * (modeMass S a + modeMass T b) := by
  have off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map) := by
    have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact Set.disjoint_left.mpr fun _ ho hi => pathComponentIn_subset (nest (ri hi)) ho
  obtain ⟨A,pA,w₁⟩ := i.work_bound_X o off
  obtain ⟨B,pB,w₂⟩ := i.work_bound_Y o off
  obtain ⟨G,pG,w₃⟩ := o.work_bound_X i off.symm
  obtain ⟨D,pD,w₄⟩ := o.work_bound_Y i off.symm
  obtain ⟨J,pJ,u⟩ := i.poly_mass_upper
  obtain ⟨K,pK,w⟩ := o.poly_mass_upper
  refine ⟨2*(A+B+G+D+J+K)+1,by positivity,?_⟩
  intro S T a b h k v rh rk
  have pe := (weightedRow_nonneg i h).trans v.parts_le.2.2.2.1
  have p {f : Space → ℝ} : 0 ≤ dirichlet f := integral_nonneg fun _ => sq_nonneg _
  have f₁ := w₁ S a h rh v.innerSide.Y _ v.innerSide.cy.continuous pe
    (fun cf kf _ e he => (core_cross_gauss i oi axis ci v.innerSide cf kf e he).trans
      (mul_le_mul_of_nonneg_left v.parts_le.1 p))
  have f₄ := w₄ T b k rk v.outside.Y _ v.outside.cy.continuous pe
    (fun cf kf _ e he => (exterior_cross_gauss o oo (nest (subset_closure axis)) co
      v.outside v.finite cf kf e he).trans (mul_le_mul_of_nonneg_left v.parts_le.2.2.1 p))
  have ctl₂ : CrossControl i o v.shell.Y (totalEnergy v v) := by
    intro f cf kf van e he
    have g := shell_cross_gauss i o oi oo axis ci co nest v.shell cf kf e he
    rw [off_flux o van,sub_zero] at g
    exact g.trans (mul_le_mul_of_nonneg_left v.parts_le.2.1 p)
  have ctl₃ : CrossControl o i v.shell.Y (totalEnergy v v) := by
    intro f cf kf van e he
    have g := shell_cross_gauss i o oi oo axis ci co nest v.shell cf kf e he
    rw [off_flux i van,zero_sub,neg_sq] at g
    exact g.trans (mul_le_mul_of_nonneg_left v.parts_le.2.1 p)
  have f₂ := w₂ S a h rh v.shell.Y _ v.shell.cy.continuous pe ctl₂
  have f₃ := w₃ T b k rk v.shell.Y _ v.shell.cy.continuous pe ctl₃
  have e := v.pairing_energy v oi oo axis ci co nest
  unfold ShapeDerivative.pairing at e
  have x := mass_pos S a
  have y := mass_pos T b
  have m : totalEnergy v v = v.magnetic v + weightedRow i h h + weightedRow o k k := rfl
  linarith only [m,e,(abs_le.mp f₁).2,(abs_le.mp f₂).1,(abs_le.mp f₃).2,(abs_le.mp f₄).1,
    u S a h rh,w T b k rk,x,y,mul_nonneg (show 0 ≤ A+B+J by positivity) y,
    mul_nonneg (show 0 ≤ G+D+K by positivity) x]

end Persist
end PlasmaLean.Circular.Construction.Flow
