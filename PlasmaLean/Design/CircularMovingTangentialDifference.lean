/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTangentialBootstrap
public import Mathlib.Algebra.Group.ForwardDiff

/-! # Finite differences of translated weak traces -/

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

variable {i j : CurvedFace} {U : Set Space} {B : Space → Space}


open scoped fwdDiff

/-- The endpoint square-function condition uses order n+1 differences
to measure n+1/2 derivatives of a Hilbert-valued curve. -/
def HalfOrbit {E : Type*} [NormedAddCommGroup E] (n : ℕ) (F : ℝ → E) : Prop :=
  Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * ‖Δ_[((2:ℝ)^j)⁻¹] ^[n+1] F 0‖^2)

namespace TangentialTrace
variable {e d : Plane} {P Q : AmbientShift} {n : ℕ} {v : gradientSpace U}
    (T : TangentialTrace U (coordinate i e))

private theorem translated_diff (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (sh : P.Translates i d) (v : gradientSpace U) (h : ℝ) (n : ℕ) (k : FaceMode) (t : ℝ) :
    let F := Δ_[h] ^[n] (fun s => P.pullGradient U s v)
    T.coeff k (F (t+h)) = cos (angularRate k d*h) * T.coeff k (F t) +
      sin (angularRate k d*h) * T.coeff (-k) (F t) := by
  induction n generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply,T.translate mu inv sh,
      show angularRate (-k) d = -angularRate k d by simp [angularRate]; ring,
      neg_neg,neg_mul,cos_neg,sin_neg,mul_add,cos_add,sin_add]
    ring
  | succ n ih =>
    have a := ih t
    have b := ih (t+h)
    dsimp only at a b
    simp only [Function.iterate_succ_apply',fwdDiff,map_sub,b,a]
    ring

private theorem rotation_step {x y z θ : ℝ} {n : ℕ} (ih : x^2 + y^2 = (2-2*cos θ)^n * z) :
    (cos θ*x + sin θ*y - x)^2 + (cos θ*y + -(sin θ*x) - y)^2 =
      (2-2*cos θ)^(n+1) * z := by
  rw [pow_succ' _ n,mul_assoc,← ih]
  linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq θ


/-- Exact finite-difference weight, with no differentiability required. -/
theorem difference_energy (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (sh : P.Translates i d) (v : gradientSpace U) (h : ℝ) (n : ℕ) (k : FaceMode) :
    let w := Δ_[h] ^[n] (fun s => P.pullGradient U s v) 0
    (T.coeff k w)^2 + (T.coeff (-k) w)^2 =
      (2-2*cos (angularRate k d*h))^n * ((T.coeff k v)^2 + (T.coeff (-k) v)^2) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,T.translate mu inv sh,mul_zero,cos_zero,
      sin_zero,one_mul,zero_mul,add_zero,pow_zero]
  | succ n ih =>
    have a := T.translated_diff mu inv sh v h n k 0
    have b := T.translated_diff mu inv sh v h n (-k) 0
    simp only [show angularRate (-k) d = -angularRate k d by simp [angularRate]; ring,
      neg_neg,neg_mul,cos_neg,sin_neg] at b
    dsimp only at a ih
    simp only [Function.iterate_succ_apply',fwdDiff,map_sub,a,b]
    exact rotation_step ih


private theorem scale_phase (n : ℕ) (w : ℝ) :
    ∃ j : ℕ, |w|^(2*n+1) ≤ 1 +
        (2^(2*n+1) / (2-2*cos 1)^(n+1)) *
          (((2:ℝ)^j)^(2*n+1) * (2-2*cos (w * ((2:ℝ)^j)⁻¹))^(n+1)) := by
  have pp : 0 < 2 - 2*cos 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
      (by linarith [Real.pi_gt_three] : 1 ≤ π) zero_lt_one
    rw [Real.cos_zero] at h
    linarith
  rcases le_total 1 |w| with h|h
  · obtain ⟨j,a,b⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
    rw [pow_succ] at b
    have p : 0 < (2:ℝ)^j := by positivity
    have s : 1 ≤ |w * ((2:ℝ)^j)⁻¹| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr p),← div_eq_mul_inv,one_le_div p]
      exact a
    have l : |w * ((2:ℝ)^j)⁻¹| ≤ π := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr p),← div_eq_mul_inv,div_le_iff₀ p]
      exact b.le.trans (by rw [mul_comm]; gcongr; linarith [Real.pi_gt_three])
    have t := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one l s
    rw [Real.cos_abs] at t
    have b' := pow_le_pow_left₀ pp.le (show 2-2*cos 1 ≤ 2-2*cos (w * ((2:ℝ)^j)⁻¹)
      by linarith) (n+1)
    refine ⟨j, (pow_le_pow_left₀ (abs_nonneg _) b.le (2*n+1)).trans ?_⟩
    rw [mul_pow]
    apply le_add_of_nonneg_of_le zero_le_one
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ ((2:ℝ)^j)^(2*n+1) * 2^(2*n+1))
      using 1
    ring
  refine ⟨0,(pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right ?_)⟩
  have q : 0 ≤ 2-2*cos (w * ((2:ℝ)^0)⁻¹) := by linarith [cos_le_one (w * ((2:ℝ)^0)⁻¹)]
  positivity

set_option maxHeartbeats 800000 in
theorem half_axis (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (sh : P.Translates i d) (c : HalfOrbit n (fun t => P.pullGradient U t v)) :
    Summable (fun k => |angularRate k d|^(2*n+1) * (T.coeff k v)^2 / R k 0) := by
  let w := fun j : ℕ => Δ_[((2:ℝ)^j)⁻¹] ^[n+1] (fun t => P.pullGradient U t v) 0
  let g := fun x : ℕ × FaceMode => ((2:ℝ)^x.1)^(2*n+1) * ((T.coeff x.2 (w x.1))^2 / R x.2 0)
  have pos : 0 ≤ g := fun x => mul_nonneg (by positivity)
    (div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le x.2 0)))
  have sm : Summable g := by
    obtain ⟨C,_,b⟩ := T.bound
    apply (summable_prod_of_nonneg pos).mpr
    refine ⟨fun j => (T.summable (w j)).mul_left (((2:ℝ)^j)^(2*n+1)),?_⟩
    unfold HalfOrbit at c
    apply (c.mul_right C).of_nonneg_of_le (fun j => tsum_nonneg (fun k => pos (j,k)))
    intro j
    change (∑' k, ((2:ℝ)^j)^(2*n+1) * ((T.coeff k (w j))^2 / R k 0)) ≤
      ((2:ℝ)^j)^(2*n+1) * ‖w j‖^2 * C
    rw [tsum_mul_left,mul_assoc,mul_comm _ C]
    exact mul_le_mul_of_nonneg_left ((T.summable _).tsum_le_of_sum_le (b _)) (by positivity)
  choose J hJ using fun k => scale_phase n (angularRate k d)
  have a := sm.comp_injective (show Function.Injective (fun k => (J k,k)) from
    fun _ _ h => congrArg Prod.snd h)
  have b := sm.comp_injective (show Function.Injective (fun k => (J k,-k)) from
    fun _ _ h => neg_injective (congrArg Prod.snd h))
  let C := (2:ℝ)^(2*n+1) / (2-2*cos 1)^(n+1)
  apply ((T.summable v).add ((a.add b).mul_left C)).of_nonneg_of_le
  · exact fun k => div_nonneg (by positivity) (zero_le_one.trans (one_le k 0))
  intro k
  have r : R (-k) 0 = R k 0 := by simp [R]
  change _ ≤ _ + C * (g (J k,k) + g (J k,-k))
  simp only [g,r,← mul_add,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans (one_le k 0))
  unfold w
  rw [T.difference_energy mu inv sh v _ _ k]
  have pc : 0 ≤ C := by
    have q : 0 ≤ 2-2*cos 1 := by linarith [cos_le_one 1]
    unfold C
    positivity
  have pt : 0 ≤ 2-2*cos (angularRate k d * ((2:ℝ)^(J k))⁻¹) := by
    linarith [cos_le_one (angularRate k d * ((2:ℝ)^(J k))⁻¹)]
  apply (mul_le_mul_of_nonneg_right (hJ k) (sq_nonneg (T.coeff k v))).trans
  rw [add_mul,one_mul]
  apply add_le_add le_rfl
  change C * _ * _ ≤ _
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)) (by positivity)) pc

/-- Two directional square functions supply exactly the half derivative
lost in the basic energy trace estimate. -/
theorem half_order (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U) (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (cp : HalfOrbit n (fun t => P.pullGradient U t v))
    (cq : HalfOrbit n (fun t => Q.pullGradient U t v)) :
    Summable (fun k => (R k 0 ^ n * T.coeff k v)^2) := by
  have a := T.half_axis mu inv hp cp
  have b := T.half_axis mu inq hq cq
  simp only [angularRate,mul_one,mul_zero,add_zero,zero_add] at a b
  apply (((T.summable v).add a |>.add b).mul_left ((3:ℝ)^(2*n+1))).of_nonneg_of_le
  · exact fun k => sq_nonneg _
  intro k
  have p := zero_lt_one.trans_le (one_le k 0)
  let x := |(k.1 : ℝ)|
  let y := |(k.2 : ℝ)|
  let m := max (max 1 x) y
  have mx : x ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have my : y ≤ m := le_max_right _ _
  have mo : 1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have dist : R k 0 ≤ 3*m := by
    simp only [R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
    change 1+x+y ≤ _
    linarith
  have mm : m^(2*n+1) ≤ 1 + x^(2*n+1) + y^(2*n+1) := by
    have xp : 0 ≤ x := abs_nonneg _
    have yp : 0 ≤ y := abs_nonneg _
    rcases max_choice (max 1 x) y with h | h
    · rcases max_choice 1 x with h' | h'
      · simp only [m,h,h',one_pow]
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      · rw [show m = x from h.trans h']
        exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
    · rw [show m = y from h]
      exact le_add_of_nonneg_left (by positivity)
  have est := pow_le_pow_left₀ p.le dist (2*n+1)
  rw [mul_pow] at est
  have h := mul_le_mul_of_nonneg_right (est.trans (mul_le_mul_of_nonneg_left mm
    (by positivity))) (sq_nonneg (T.coeff k v))
  simp only [← add_div,← mul_div_assoc]
  rw [le_div_iff₀ p,mul_pow,← pow_mul,mul_comm n 2]
  rw [pow_succ] at h
  unfold x y at h
  linarith only [h]

/-- Endpoint realization at integer order n from fractional orbit data. -/
theorem realize_half (hn : 4 ≤ n)
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U) (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (cp : HalfOrbit n (fun t => P.pullGradient U t v))
    (cq : HalfOrbit n (fun t => Q.pullGradient U t v)) :
    ∃ x : ScalarModes, ∀ k, realLoad (synthesis n x) k = T.coeff k v := by
  let y := fun k => R k 0 ^ n * T.coeff k v
  have sm : Summable (fun k => (y k)^2) := T.half_order mu inv inq hp hq cp cq
  have m : Memℓp y 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using sm
  let x : ScalarModes := ((2*π)^2)⁻¹ • (⟨y,m⟩ : ScalarModes)
  refine ⟨x,fun k => ?_⟩
  rw [realLoad_synthesis hn]
  change (2*π)^2 * (((2*π)^2)⁻¹ * (R k 0 ^ n * T.coeff k v) / R k 0 ^ n) = _
  have pos := zero_lt_one.trans_le (one_le k 0)
  field_simp

end TangentialTrace
end Frequency
end Persist
end PlasmaLean.Circular.Construction.Flow
