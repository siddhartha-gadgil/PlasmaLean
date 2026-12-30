/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Dual

/-! # Fourier costs for a real periodic scalar and its two first derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

abbrev Mode := FaceMode → ℂ
abbrev RealPoly (S : Finset FaceMode) (a : Mode) : Label := Complex.reCLM ∘ facePoly S a

def cost (S : Finset FaceMode) (a : Mode) := ∑ k ∈ S, halfWeight k * ‖a k‖^2

def first (S : Finset FaceMode) (a : Mode) := ∑ k ∈ S, halfWeight k ^ 2 * ‖a k‖^2

def zeroth (S : Finset FaceMode) (a : Mode) := ∑ k ∈ S, ‖a k‖^2

theorem weight_sq (k : FaceMode) :
    halfWeight k ^ 2 = 1 + (k.1 : ℝ)^2 + (k.2 : ℝ)^2 := Real.sq_sqrt (by positivity)

/-- A finite bound controls the actual sum, including summability. -/
theorem total {a : Mode} (h : ∀ S, cost S a ≤ M) :
    Summable (fun k => halfWeight k * ‖a k‖^2) ∧ halfCost a ≤ M := by
  have sm := summable_of_sum_le (c := M)
    (fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg ‖a k‖)) h
  exact ⟨sm, le_of_tendsto sm.hasSum (Eventually.of_forall h)⟩

theorem first_eq (S : Finset FaceMode) (a : Mode) :
    first S a = zeroth S a + (∑ k ∈ S, (k.1:ℝ)^2 * ‖a k‖^2) +
      ∑ k ∈ S, (k.2:ℝ)^2 * ‖a k‖^2 := by
  simp only [first,zeroth,weight_sq,add_mul,one_mul,Finset.sum_add_distrib]

theorem derivative (c : ContDiff ℝ 1 w) (p : Periodic w)
    (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) (k : FaceMode) :
    ‖loadCoeff (fun q => fderiv ℝ w q d) k‖^2 =
      ((k.1:ℝ)*d.1 + (k.2:ℝ)*d.2)^2 * ‖loadCoeff w k‖^2 := by
  let v := fun q => fderiv ℝ w q d
  have cv : Continuous v := (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let r := (k.1:ℝ)*d.1 + (k.2:ℝ)*d.2
  have e (b : ℂ) : (b * conj (loadCoeff v k)).re =
      -(Complex.I * (r:ℂ) * b * conj (loadCoeff w k)).re := by
    let a := fun _ : FaceMode => b
    have eq := Load.test_parts c p (facePoly_real_smooth {k} a)
      (facePoly_real_periodic {k} a) d hd
    change SmoothBoundary.cell (fun q => (facePoly {k} a q).re * v q) =
      -SmoothBoundary.cell (fun q => w q * fderiv ℝ (fun z => (facePoly {k} a z).re) q d) at eq
    simp_rw [facePoly_real_fderiv,facePoly_fderiv,mul_comm (w _)] at eq
    rw [facePoly_load _ _ cv,facePoly_load _ _ c.continuous,← mul_neg] at eq
    simpa only [Finset.sum_singleton,a,r,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_intCast] using mul_left_cancel₀ (sq_pos_of_pos two_pi_pos).ne' eq
  have re := e 1
  have im := e Complex.I
  simp [Complex.mul_re,Complex.mul_im] at re im
  change _ = r^2 * _
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.normSq_apply,re,im]
  ring

theorem first_bessel (c : ContDiff ℝ 1 w) (p : Periodic w) (T : Finset FaceMode) :
    (2 * π)^2 * first T (loadCoeff w) ≤ mass w +
      mass (fun q => fderiv ℝ w q (1,0)) + mass (fun q => fderiv ℝ w q (0,1)) := by
  have e (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) := by
    have e := bessel (mem ((c.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := d))) 2) T
    simp only [derivative c p d hd] at e
    exact e
  rw [first_eq,mul_add,mul_add]
  refine add_le_add (add_le_add (bessel (mem c.continuous 2) T) ?_) ?_
  · simpa using e (1,0) (.inl rfl)
  · simpa using e (0,1) (.inr rfl)

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
