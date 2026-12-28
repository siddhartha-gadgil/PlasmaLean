/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatEnvelope

/-! # Gaussian derivative estimates at the cubic diffusion scale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u v s h b R r z x y L a A K : ℝ}


/-- Spatial derivative weights remaining after cancellation of the
principal second derivative. The s³ weight on the second derivative is
essential to time integrability. -/
def remainder (s u x : ℝ) :=
  |bell u x| + s * |first u x| + s^3 * |second u x| +
    s^4 * |third u x| + s^6 * |fourth u x|

theorem remainder_nonneg (ps : 0 ≤ s) (u x : ℝ) : 0 ≤ remainder s u x := by
  unfold remainder
  positivity

theorem remainder_bound (ps : 0 < s) (small : s ≤ 1) (pu : 0 < u)
    (pk : 1 ≤ K) (low : s^3 ≤ K^2*u) (x : ℝ) :
    remainder s u x ≤ K^4 / √s * envelope u x := by
  have k : 0 < K := zero_lt_one.trans_le pk
  have m : 0 < √s := sqrt_pos_of_pos ps
  have n : √s ≤ 1 := sqrt_le_one.mpr small
  have l : s * √s ≤ K * √u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt ps.le,mul_pow,sq_sqrt pu.le,← pow_succ]
    exact low
  have a : 1 ≤ K^4 / √s := by
    rw [le_div_iff₀ m,one_mul]
    exact n.trans (one_le_pow₀ pk)
  have c : s ≤ K^4 / √s * √u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ m]
    exact l.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ pk (by norm_num)) (sqrt_nonneg _))
  have e : s^3 ≤ K^4 / √s * √u ^ 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ m,sq_sqrt pu.le]
    exact (mul_le_of_le_one_right (by positivity) n).trans
      (low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pk (by norm_num)) pu.le))
  have f : s^4 ≤ K^4 / √s * √u ^ 3 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ m]
    have j := mul_le_mul low l (by positivity) (by positivity)
    refine le_trans (le_of_eq (by ring)) (j.trans ?_)
    rw [show K^2 * u * (K * √u) = K^3 * √u ^ 3 by
      rw [pow_succ (√u) 2,sq_sqrt pu.le]; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ pk (by norm_num)) (by positivity)
  have g : s^6 ≤ K^4 / √s * √u ^ 4 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ m]
    have j := pow_le_pow_left₀ (by positivity) low 2
    rw [← pow_mul,mul_pow,←pow_mul] at j
    rw [show √u^4 = u^2 by rw [show 4=2*2 by norm_num,pow_mul,sq_sqrt pu.le] ]
    exact (mul_le_of_le_one_right (by positivity) n).trans j
  unfold remainder envelope
  simp only [mul_add,← mul_assoc]
  gcongr
  exact le_mul_of_one_le_left (abs_nonneg _) a

theorem bell_tail (pb : 0 < b) (ph : 0 < h) (d : h ≤ |x|) :
    bell (b^2) x ≤ 4*b/h^2 := by
  have l : 0 < x^2 := (pow_pos ph 2).trans_le (by simpa using pow_le_pow_left₀ ph.le d 2)
  rw [bell,sqrt_sq pb.le,neg_div,exp_neg]
  have a := add_one_le_exp (x^2/(4*b^2))
  have e := (lt_add_one _).le.trans a
  have k := one_div_le_one_div_of_le (by positivity : 0 < x^2/(4*b^2)) e
  rw [one_div] at k
  refine (div_le_div_of_nonneg_right k pb.le).trans ?_
  rw [one_div,inv_div,div_right_comm,show 4*b^2 / b = 4*b by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by simpa using pow_le_pow_left₀ ph.le d 2)

theorem bell_core (pb : 0 < b) (d : |x| ≤ b) :
    exp (-1/4) / b ≤ bell (b^2) x := by
  rw [bell,sqrt_sq pb.le]
  apply div_le_div_of_nonneg_right _ pb.le
  rw [exp_le_exp,le_div_iff₀ (by positivity)]
  have e : x^2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) d 2
  linarith

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
