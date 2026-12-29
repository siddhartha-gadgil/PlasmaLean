/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Direction

/-! # Summability of the measured half derivative from two directional tests -/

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

variable {i j : CurvedFace} {X Y : Map3} {f g : Label}
variable {U V : Plane → Plane} {w r s : Label} {E : ℝ}

theorem dual (h : Square f) (S : Finset FaceMode) (g : FaceMode → ℤ) (d : Plane)
    (dx : ∀ a q, fderiv ℝ (facePoly S a) q d =
      facePoly S (fun k => Complex.I * (g k : ℂ) * a k) q) :
    response (fun _ => d) f (Complex.reCLM ∘ facePoly S (dualMode (loadCoeff f) g)) =
      -((2*π)^2 * modeMass S (dualMode (loadCoeff f) g)) := by
  let a := loadCoeff f
  let b := dualMode a g
  let c := fun k => Complex.I * (g k : ℂ) * b k
  have e : response (fun _ => d) f (Complex.reCLM ∘ facePoly S b) =
      (2*π)^2 * ∑ k ∈ S, (c k * conj (a k)).re := by
    change (∫ q, f q * fderiv ℝ (fun z => (facePoly S b z).re) q d ∂cellMeasure) = _
    simp_rw [facePoly_real_fderiv,dx,mul_comm (f _)]
    exact poly_pair S c h
  have ek (k) : (c k * conj (a k)).re = -((g k : ℝ)^2 * ‖a k‖^2 / R k 0) := by
    have eq : c k * conj (a k) =
        -((g k : ℂ)^2 * (a k * conj (a k)) / (R k 0 : ℂ)) := by
      dsimp only [c,b,dualMode]
      rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc,← sq,mul_pow,Complex.I_sq]
      ring
    rw [eq,Complex.mul_conj,← Complex.sq_norm]
    norm_cast
  rw [e,dual_mode_mass]
  simp only [ek,Finset.sum_neg_distrib,mul_neg]
  rfl

theorem weight_bound (k : FaceMode) : halfWeight k ≤ R k 0 := by
  apply le_of_sq_le_sq _ (zero_le_one.trans (Frequency.one_le _ _))
  have t : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  simp only [Frequency.R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero,t]
  nlinarith [sq_abs (k.1:ℝ),sq_abs (k.2:ℝ),abs_nonneg (k.1:ℝ),abs_nonneg (k.2:ℝ),
    mul_nonneg (abs_nonneg (k.1:ℝ)) (abs_nonneg (k.2:ℝ))]

/-- The full half-order series for the weighted height is finite. The
proof first bounds *finite* mode sums and only then forms the series. -/
theorem half (h : Square f) (cu : Continuous U) (cv : Continuous V)
    (inv : Inverse i U V) (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    (en : 0 ≤ E) (x : Tests i j U f E) (y : Tests i j V f E) :
    Half i f := by
  have k := weighted_square i h
  let a := loadCoeff (weighted i f)
  have dir (g : FaceMode → ℤ) (d : Plane)
      (dx : ∀ S a q, fderiv ℝ (facePoly S a) q d =
        facePoly S (fun k => Complex.I * (g k : ℂ) * a k) q) :
      ∃ D : ℝ, ∀ S, modeMass S (dualMode a g) ≤ D := by
    obtain ⟨C,pc,go⟩ := direction h cu cv inv off en x y d
    refine ⟨C/((2*π)^2)^2,?_⟩
    intro S
    have t := go S (dualMode a g)
    rw [dual k S g d (dx S),neg_sq,mul_pow] at t
    have p : 0 ≤ modeMass S (dualMode a g) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans (Frequency.one_le j 0)) (sq_nonneg _)
    rcases p.eq_or_lt with zero|pos
    · rw [← zero]
      positivity
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ pos
    unfold a at *
    linarith only [t]
  obtain ⟨A,u⟩ := dir Prod.fst (1,0) facePoly_fst
  obtain ⟨B,v⟩ := dir Prod.snd (0,1) facePoly_snd
  apply summable_of_sum_le (c:=3*(mass (weighted i f)/(2*π)^2 + A + B))
    (fun t => mul_nonneg (zero_le_one.trans (halfWeight_one t)) (sq_nonneg _))
  intro S
  have m : (∑ k ∈ S, ‖a k‖^2) ≤ mass (weighted i f)/(2*π)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact bessel k S
  apply le_trans _ ((split_mass S a).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add m (u S)) (v S)) (by norm_num)))
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight_bound j) (sq_nonneg _)

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
