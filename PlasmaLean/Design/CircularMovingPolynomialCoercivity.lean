/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPolynomialMass
public import PlasmaLean.Design.CircularMovingPolynomialTest

/-! # Half-order coercivity for real trigonometric heights -/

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

theorem dual_mode_mass (S : Finset FaceMode) (a : FaceMode → ℂ) (g : FaceMode → ℤ) :
    modeMass S (dualMode a g) = ∑ k ∈ S, (g k:ℝ)^2 * ‖a k‖^2 / R k 0 := by
  apply Finset.sum_congr rfl
  intro k _
  have p := zero_lt_one.trans_le (one_le k 0)
  simp only [dualMode,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_pow,mul_pow,sq_abs]
  field_simp

theorem split_mass (S : Finset FaceMode) (a : FaceMode → ℂ) :
    modeMass S a ≤ 3 * ((∑ k ∈ S, ‖a k‖^2) + modeMass S (dualMode a Prod.fst) +
      modeMass S (dualMode a Prod.snd)) := by
  rw [dual_mode_mass,dual_mode_mass,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have e := dual_lower (fun _ : Unit => k) (fun _ => ‖a k‖)
  simp only [Fintype.sum_unique,dualFirst,dualSecond] at e
  convert e using 1
  ring

def Tested (i j : CurvedFace) (h : Label) (E : ℝ) :=
  weightedRow i h h ≤ E ∧ ∀ {d w b}, AngularLift i j d w b → angularTest h w d ^ 2 ≤ 3*b*E

theorem CurvedFace.mode_bound (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) (d : Plane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      Tested i j h E →
      angularTest h (Complex.reCLM ∘ facePoly S a) d = (2*π)^2 * modeMass S a →
      modeMass S a ≤ C * E := by
  obtain ⟨A,pA,lift⟩ := i.frame_lift j off d
  refine ⟨3*A / ((2*π)^2)^2,by positivity,?_⟩
  intro S a h E test ev
  have t := test.2 (lift S a Complex.reCLM
    (Complex.reCLM.opNorm_le_bound zero_le_one fun z => by simpa using Complex.abs_re_le_norm z))
  rw [ev,mul_pow] at t
  have p : 0 ≤ modeMass S a :=
    Finset.sum_nonneg fun k _ => mul_nonneg (zero_le_one.trans (one_le k 0)) (sq_nonneg _)
  rcases p.eq_or_lt with zero|pos
  · rw [← zero]
    exact mul_nonneg (by positivity) ((weightedRow_nonneg i h).trans test.1)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ pos
  linarith only [t]

theorem CurvedFace.poly_test_bound (i j : CurvedFace)
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ) (h : Label) (E : ℝ),
      (∀ q, facePoly S a q = (h q : ℂ)) → Tested i j h E → modeMass S a ≤ C * E := by
  obtain ⟨A,pA,mass⟩ := i.poly_mass
  obtain ⟨B,pB,first⟩ := i.mode_bound j off (1,0)
  obtain ⟨D,pD,second⟩ := i.mode_bound j off (0,1)
  refine ⟨3*(A / (2*π)^2 + B + D),by positivity,?_⟩
  intro S a h E real test
  have x := first S (dualMode a Prod.fst) h E test
    (by rw [dual_mode_mass,polynomial_test_fst S a real])
  have y := second S (dualMode a Prod.snd) h E test
    (by rw [dual_mode_mass,polynomial_test_snd S a real])
  have z : (∑ k ∈ S, ‖a k‖^2) ≤ A / (2*π)^2 * E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact (mass S a h real).trans (mul_le_mul_of_nonneg_left test.1 pA)
  linarith only [split_mass S a,x,y,z]

theorem polynomial_coercivity (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S T : Finset FaceMode) (a b : FaceMode → ℂ)
      (h k : Label) (v : ShapeDerivative i o h k),
      (∀ q, facePoly S a q = (h q : ℂ)) → (∀ q, facePoly T b q = (k q : ℂ)) →
      modeMass S a + modeMass T b ≤ C * totalEnergy v v := by
  have off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map) := by
    have ri : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact subset_union_right
    exact Set.disjoint_left.mpr fun _ ho hi => pathComponentIn_subset (nest (ri hi)) ho
  obtain ⟨A,pA,inner⟩ := i.poly_test_bound o off
  obtain ⟨B,pB,outer⟩ := o.poly_test_bound i off.symm
  refine ⟨A+B+1,by positivity,?_⟩
  intro S T a b h k v rh rk
  have ch : ContDiff ℝ 1 h := by
    simpa only [rh,Complex.ofReal_re] using (facePoly_real_smooth S a (n := 1))
  have ck : ContDiff ℝ 1 k := by
    simpa only [rk,Complex.ofReal_re] using (facePoly_real_smooth T b (n := 1))
  have x := inner S a h _ rh ⟨v.parts_le.2.2.2.1,
    fun test => test.inner oi oo axis ci co nest v ch⟩
  have y := outer T b k _ rk ⟨v.parts_le.2.2.2.2,
    fun test => test.outer oi oo axis ci co nest v ck⟩
  linarith only [x,y,(weightedRow_nonneg i h).trans v.parts_le.2.2.2.1]

end Persist
end PlasmaLean.Circular.Construction.Flow
