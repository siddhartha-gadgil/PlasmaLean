/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialDifference

/-! # Dyadic square functions for angular displacements -/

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


open scoped RealInnerProductSpace

namespace Frequency


private theorem phase_square (t : ℝ) : 2-2*cos t ≤ t^2 := by
  have e := Real.cos_two_mul (t/2)
  rw [show 2*(t/2) = t by ring] at e
  have b := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := t/2)) 2
  rw [sq_abs,sq_abs] at b
  linarith [Real.sin_sq_add_cos_sq (t/2)]

/-- Contribution of a frequency at a dyadic translation step to the
half-integer square function of a smoothed displacement gradient. -/
def phaseMass (n : ℕ) (r w : ℝ) (j : ℕ) :=
  ((2:ℝ)^j)^(2*n+1) * (r * (2 - 2*cos (w * ((2:ℝ)^j)⁻¹))^(n+1))

theorem phaseMass_nonneg (n : ℕ) {r : ℝ} (hr : 1 ≤ r) (w : ℝ) (j : ℕ) :
    0 ≤ phaseMass n r w j := by
  have h : 0 ≤ 2 - 2*cos (w * ((2:ℝ)^j)⁻¹) :=
    by linarith [Real.cos_le_one (w * ((2:ℝ)^j)⁻¹)]
  unfold phaseMass
  positivity

/-- Frequency-uniform endpoint upper bound. The low and high scale
ranges each have a geometric majorant with ratio one half. -/
theorem phaseMass_upper (n : ℕ) {r w : ℝ} (hr : 1 ≤ r) (hw : |w| ≤ r) :
    Summable (phaseMass n r w) ∧
    (∑' j, phaseMass n r w j) ≤ (4^(n+1)+4) * (r^(n+1))^2 := by
  obtain ⟨J,lo,hi⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have high (j : ℕ) : phaseMass n r w (j+J) ≤
      (2*(r^(n+1))^2) * (1/2:ℝ)^j := by
    let a := (2:ℝ)^(j+J)
    have pa : 0 < a := by unfold a; positivity
    have q : 0 ≤ 2 - 2*cos (w*a⁻¹) := by linarith [cos_le_one (w*a⁻¹)]
    have s : 2 - 2*cos (w*a⁻¹) ≤ (r*a⁻¹)^2 := by
      apply (phase_square _).trans
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2)
        (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ q s (n+1)) (zero_le_one.trans hr))
      (by positivity : 0 ≤ a^(2*n+1))).trans
    calc
      _ = (r^(n+1))^2 * (r / a) := by
        rw [← pow_mul (r*a⁻¹),mul_pow,inv_pow]
        rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ _ (2*n+1),pow_succ _ (2*n+1)]
        field_simp
        ring
      _ ≤ (r^(n+1))^2 * (2 * (1/2:ℝ)^j) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [div_le_iff₀ pa]
        apply hi.le.trans
        unfold a
        rw [pow_add,pow_succ,one_div,inv_pow]
        field_simp
        rw [pow_add,mul_comm]
      _ = _ := by ring
  have geo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have sum := (geo.mul_left (2*(r^(n+1))^2)).of_nonneg_of_le
    (fun j => phaseMass_nonneg n hr w (j+J)) high
  have sm := (summable_nat_add_iff J).mp sum
  refine ⟨sm,?_⟩
  rw [← sm.sum_add_tsum_nat_add J]
  have tail := sum.tsum_le_tsum high (geo.mul_left _)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at tail
  have low (j : ℕ) (hj : j ∈ Finset.range J) :
      phaseMass n r w j ≤ (r^(2*n+1)*4^(n+1)) * (2:ℝ)^j := by
    have s : (2:ℝ)^j ≤ r :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.mem_range.mp hj).le).trans lo
    let t := w * ((2:ℝ)^j)⁻¹
    have q : 0 ≤ 2-2*cos t := by linarith [cos_le_one t]
    have b : 2-2*cos t ≤ 4 := by linarith [neg_one_le_cos t]
    unfold phaseMass
    rw [pow_succ _ (2*n),pow_succ r (2*n)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s (2*n))
      (by positivity : 0 ≤ (2:ℝ)^j)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ q b (n+1)) (zero_le_one.trans hr)) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have head := Finset.sum_le_sum low
  rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)] at head
  have h := mul_le_mul_of_nonneg_left (by linarith : ((2:ℝ)^J-1)/(2-1) ≤ r)
    (by positivity : 0 ≤ r^(2*n+1)*4^(n+1))
  apply (add_le_add (head.trans h) tail).trans
  exact le_of_eq (by ring)


/-- The height's order n+1 Sobolev mass controls all dyadic scales together,
including the energy weight R of its smoothed lift. -/
theorem phaseMass_sum {n : ℕ} {a : FaceMode → ℝ} {freq : FaceMode → ℝ}
    (hfreq : ∀ k, |freq k| ≤ R k 0) (ha : Summable fun k => (R k 0 ^ (n+1) * a k)^2) :
    let A := fun j : ℕ => ((2:ℝ)^j)^(2*n+1) *
      (∑' k, R k 0 * (a k)^2 * (2 - 2*cos (freq k * ((2:ℝ)^j)⁻¹))^(n+1))
    Summable A ∧ (∑' j, A j) ≤ (4^(n+1)+4) * ∑' k, (R k 0 ^ (n+1) * a k)^2 := by
  let f := fun p : FaceMode × ℕ => phaseMass n (R p.1 0) (freq p.1) p.2 * (a p.1)^2
  have pf : 0 ≤ f := fun p =>
    mul_nonneg (phaseMass_nonneg n (one_le p.1 0) _ _) (sq_nonneg _)
  have m (k : FaceMode) := phaseMass_upper n (one_le k 0) (hfreq k)
  have bound (k : FaceMode) :
      (∑' j, f (k,j)) ≤ (4^(n+1)+4) * (R k 0 ^ (n+1) * a k)^2 := by
    dsimp only [f]
    rw [tsum_mul_right,mul_pow (R k 0 ^ (n+1)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (m k).2 (sq_nonneg _)
  have hs := (ha.mul_left ((4:ℝ)^(n+1)+4)).of_nonneg_of_le
    (fun k => tsum_nonneg fun j => pf (k,j)) bound
  have hf : Summable f := (summable_prod_of_nonneg pf).mpr
    ⟨fun k => (m k).1.mul_right ((a k)^2),hs⟩
  have hj := ((summable_prod_of_nonneg (show 0 ≤ fun p : ℕ × FaceMode => f p.swap from
    fun p => pf p.swap)).mp hf.prod_symm).2
  dsimp only
  have eq (j : ℕ) :
      ((2:ℝ)^j)^(2*n+1) *
        (∑' k, R k 0 * (a k)^2 * (2 - 2*cos (freq k * ((2:ℝ)^j)⁻¹))^(n+1)) =
        ∑' k, f (k,j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    unfold f phaseMass
    ring
  simp_rw [eq]
  refine ⟨hj,?_⟩
  have le := hs.tsum_le_tsum bound (ha.mul_left _)
  rw [tsum_mul_left] at le
  have he : Summable (Function.uncurry (fun k j => f (k,j))) := hf
  exact he.tsum_comm.le.trans le

/-- Every individual displacement difference has finite lift energy. -/
theorem phase_single {n : ℕ} {a : FaceMode → ℝ}
    (ha : Summable fun k => (R k 0 ^ (n+1) * a k)^2) (freq : FaceMode → ℝ) (h : ℝ) :
    Summable (fun k => R k 0 * (a k)^2 * (2-2*cos (freq k*h))^(n+1)) := by
  apply (ha.mul_right ((4:ℝ)^(n+1))).of_nonneg_of_le
  · intro k
    have p := one_le k 0
    have b : 0 ≤ 2-2*cos (freq k*h) := by linarith [cos_le_one (freq k*h)]
    positivity
  intro k
  have p := one_le k 0
  have b : 0 ≤ 2-2*cos (freq k*h) := by linarith [cos_le_one (freq k*h)]
  have c : 2-2*cos (freq k*h) ≤ 4 := by linarith [neg_one_le_cos (freq k*h)]
  rw [mul_pow,← pow_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_self_pow₀ p (by omega)) (sq_nonneg _))
    (pow_le_pow_left₀ b c _) (by positivity) (by positivity)

end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
