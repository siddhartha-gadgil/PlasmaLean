/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadGap
public import PlasmaLean.Design.CircularMovingGraphLoadMass
public import PlasmaLean.Design.CircularMovingGraphLoadFourier
public import PlasmaLean.Design.CircularMovingSmoothArea

/-! # Wall estimates for independent continuous normal heights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


open PhaseData
open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate
namespace CurvedFace


variable {w g : Plane → ℝ}

private theorem load_deriv_sum (c : ContDiff ℝ 1 w) (p : Periodic w)
    (d : Plane) (hd : d = (1,0) ∨ d = (0,1)) :
    Summable (fun k : FaceMode =>
      ((k.1:ℝ)*d.1 + (k.2:ℝ)*d.2)^2 * ‖loadCoeff w k‖^2) := by
  let v := fun q => fderiv ℝ w q d
  have cv : Continuous v := (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply (Load.trace_sum cv).summable.congr
  intro k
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

private theorem load_half_sum (c : ContDiff ℝ 1 w) (p : Periodic w) :
    Summable (fun k => halfWeight k * ‖loadCoeff w k‖^2) := by
  have x := load_deriv_sum c p (1,0) (.inl rfl)
  have y := load_deriv_sum c p (0,1) (.inr rfl)
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _)) _
    (((Load.trace_sum c.continuous).summable.add x).add y)
  intro k
  simp only [mul_zero,mul_one,zero_add,add_zero]
  have a := mul_le_mul_of_nonneg_right (halfWeight_one k)
    (zero_le_one.trans (halfWeight_one k))
  have b : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  have e : halfWeight k ≤ 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := by linarith
  exact (mul_le_mul_of_nonneg_right e (sq_nonneg ‖loadCoeff w k‖)).trans_eq (by ring)

theorem load_pair_limit (c : Continuous w) (b : Continuous g) :
    Tendsto (fun S => SmoothBoundary.cell (fun q => (facePoly S (loadCoeff w) q).re * g q))
      atTop (𝓝 (SmoothBoundary.cell (fun q => w q * g q))) := by
  have add (k) : loadCoeff (w+g) k = loadCoeff w k + loadCoeff g k := by
    have cw := (faceWave_diff k).continuous.star
    have u := faceMean_add ((Complex.continuous_ofReal.comp c).mul cw)
      ((Complex.continuous_ofReal.comp b).mul cw)
    simpa only [loadCoeff,Pi.mul_def,Pi.add_apply,Complex.ofReal_add,add_mul,Function.comp_def,
      starRingEnd_apply,Pi.add_def,Pi.star_apply] using u
  have pair (k) : (loadCoeff w k * conj (loadCoeff g k)).re =
      (‖loadCoeff (w+g) k‖^2 - ‖loadCoeff w k‖^2 - ‖loadCoeff g k‖^2) / 2 := by
    simp only [add,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im]
    ring
  have h := (((Load.trace_sum (c.add b)).sub (Load.trace_sum c)).sub (Load.trace_sum b))
  have t := (tendsto_const_nhds (x := (2*π)^2)).mul ((show Tendsto _ atTop _ from h).div_const 2)
  have eq : (2*π)^2 * ((Load.traceMass (w+g) - Load.traceMass w - Load.traceMass g) / 2) =
      SmoothBoundary.cell (fun q => w q * g q) := by
    erw [← mul_div_assoc,mul_sub,mul_sub,← Load.trace_parseval,← Load.trace_parseval,
      ← Load.trace_parseval,cell_eq ((c.add b).pow 2),cell_eq (c.pow 2),cell_eq (b.pow 2),
      cell_eq (c.mul b),← integral_sub (cell_integrable ((c.add b).pow 2))
      (cell_integrable (c.pow 2)),← integral_sub
      ((cell_integrable ((c.add b).pow 2)).sub (cell_integrable (c.pow 2)))
      (cell_integrable (b.pow 2)),← integral_div]
    apply integral_congr_ae
    filter_upwards with q
    simp only [Pi.add_apply,Pi.pow_apply,Pi.sub_apply,Pi.mul_apply]
    ring
  rw [← eq]
  simp_rw [facePoly_load _ _ b,pair,← Finset.sum_div]
  exact t

theorem loadFourier (i : CurvedFace) {f : Plane → ℝ}
    (cf : ContDiff ℝ 1 f) (pf : Periodic f) :
    let w := fun q => i.area q * f q * i.speed q
    let a := loadCoeff w
    (∀ S, modeMass S a ≤ 2 * halfCost (i.coefficients (i.density (i.loadNormalSpeed f)))) ∧
      ∀ g : Plane → ℝ, Continuous g →
      Tendsto (fun S => SmoothBoundary.cell (fun q => (facePoly S a q).re * g q))
        atTop (𝓝 (SmoothBoundary.cell (fun q => w q * g q))) := by
  intro w a
  have c : ContDiff ℝ 1 w := (i.area_smooth.mul cf).mul i.an.contDiff
  have p : Periodic i.speed := by
    constructor
    · intro x y
      simpa using clock_periods i.vel (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using clock_periods i.vel (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  have pw : Periodic w := by
    constructor <;> intro x y <;>
      simp [w,i.area_periodic.first,i.area_periodic.second,pf.first,pf.second,p.first,p.second]
  have coeff (k : FaceMode) :
      i.coefficients (i.density (i.loadNormalSpeed f)) k = loadCoeff w (-k) := by
    simp [ClockFace.coefficients,ClockFace.weighted,density,loadNormalSpeed,loadCoeff,
      w,faceWave_neg,Pi.mul_def]
  refine ⟨?_,fun g b => load_pair_limit c.continuous b⟩
  intro S
  simp only [halfCost,coeff,loadCoeff_neg,Complex.norm_conj]
  have b := (load_half_sum c pw).sum_le_tsum S
    (fun k _ => mul_nonneg (zero_le_one.trans (halfWeight_one k)) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
  rw [modeMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have t : halfWeight k ^ 2 = 1+(k.1:ℝ)^2+(k.2:ℝ)^2 := Real.sq_sqrt (by positivity)
  simp only [Frequency.R,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,sub_zero]
  apply le_of_sq_le_sq _ (by linarith [halfWeight_one k])
  nlinarith [sq_abs (k.1:ℝ),sq_abs (k.2:ℝ),sq_nonneg (1-|(k.1:ℝ)|),
    sq_nonneg (1-|(k.2:ℝ)|),sq_nonneg (|(k.1:ℝ)|-|(k.2:ℝ)|),sq_nonneg (k.1:ℝ),
    sq_nonneg (k.2:ℝ)]

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
