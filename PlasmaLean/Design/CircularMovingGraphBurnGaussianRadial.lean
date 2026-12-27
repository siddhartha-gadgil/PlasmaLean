/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasLaunchGaussian
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Exact gamma energy law for a three-dimensional velocity Gaussian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

/-- The dimensionless variable is energy divided by pressure temperature. -/
def gammaWeight (y : ℝ) := 2 / √π * √y * exp (-y)

theorem gamma_mass : ∫ y in Ioi (0:ℝ), gammaWeight y = 1 := by
  have q := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=1/2) (b:=1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [one_div (1:ℝ),inv_one,div_one,one_rpow,mul_one,one_mul,div_one,
    Gamma_add_one (by norm_num),Gamma_one_half_eq] at q
  simp only [rpow_one,neg_one_mul,← sqrt_eq_rpow] at q
  simp only [gammaWeight,mul_assoc]
  rw [integral_const_mul,q]
  have p := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

private theorem gamma_raw (k : ℝ → ℝ) :
    (∫ y in Ioi (0:ℝ), gammaWeight y * k y) =
      (4 / √π) * ∫ x in Ioi (0:ℝ), x^2 * (exp (-(x^2)) * k (x^2)) := by
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ)<2),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [smul_eq_mul,show (2:ℝ)-1=1 by norm_num,rpow_one,rpow_two,gammaWeight,
    Real.sqrt_sq (le_of_lt hx)]
  ring

private theorem gamma_ratio (k : ℝ → ℝ) :
    (∫ v : Space, gasMax 1 v * k (‖v‖^2)) =
      (3:ℝ)*volume.real (Metric.ball (0:Space) 1)/gasZ 1 * (√π/4) *
        (∫ y in Ioi (0:ℝ), gammaWeight y*k y) := by
  unfold gasMax
  rw [gamma_raw, integral_fun_norm_addHaar (volume : Measure Space)
    (fun r => exp (-(1:ℝ)*r^2) / gasZ 1 * k (r^2))]
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  simp only [dim,Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,neg_one_mul,div_mul_eq_mul_div,
    ← mul_div_assoc,integral_div]
  have p := Real.sqrt_pos.mpr Real.pi_pos
  norm_num
  field_simp

theorem radial (k : ℝ → ℝ) :
    (∫ v : Space, gasMax 1 v * k (‖v‖^2)) =
      ∫ y in Ioi (0:ℝ), gammaWeight y*k y := by
  have e := gamma_ratio (fun _ => 1)
  simp only [mul_one,gasMax_mass (by norm_num : (0:ℝ)<1),gamma_mass] at e
  rw [gamma_ratio,← e,one_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
