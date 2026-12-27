/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateTail
public import PlasmaLean.Design.CircularMovingGraphBurnTruncate
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # A fixed Gaussian probability space for comparing cut temperatures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

/-- Physical velocity is √(T/d) times the standard velocity for kinetic coefficient d. -/
def standard := volume.withDensity (fun v => ENNReal.ofReal (gasMax 1 v))
def energyAt (T : ℝ) (v : Space) := T*‖v‖^2

theorem integral_standard (k : Space → ℝ) :
    (∫ v, k v ∂standard) = ∫ v, gasMax 1 v*k v := by
  unfold standard
  rw [integral_withDensity_eq_integral_toReal_smul (by unfold gasMax; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (gasMax_pos zero_lt_one _).le,smul_eq_mul]

instance standard_prob : IsProbabilityMeasure standard := by
  rw [isProbabilityMeasure_iff_real]
  have e := integral_standard (fun _ => 1)
  simpa only [integral_const,smul_eq_mul,mul_one,gasMax_mass zero_lt_one] using e

theorem energy_law (T : ℝ) (k : ℝ → ℝ) :
    (∫ v, k (energyAt T v) ∂standard) = average T k := by
  rw [integral_standard]
  unfold energyAt
  rw [radial (fun y => k (T*y))]
  rfl

theorem energy_mean (T : ℝ) : (∫ v, energyAt T v ∂standard) = 3*T/2 :=
  (energy_law T id).trans (mean_energy T)

theorem energy_second (T : ℝ) : (∫ v, (energyAt T v)^2 ∂standard) = (15/4)*T^2 := by
  rw [energy_law T (fun y => y^2)]
  have q := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=1/2+1+1) (b:=1)
    (by norm_num) (by norm_num) (by norm_num)
  rw [one_div (1:ℝ),inv_one,div_one,one_rpow,mul_one,one_mul,div_one,
    Gamma_add_one (by norm_num),Gamma_add_one (by norm_num),
    Gamma_add_one (by norm_num),Gamma_one_half_eq] at q
  simp only [rpow_one,neg_one_mul] at q
  unfold average
  have p := sqrt_pos.mpr Real.pi_pos
  calc
    _ = 2/√π*T^2 * (∫ y in Ioi (0:ℝ), y^((1:ℝ)/2+1+1)*exp (-y)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have py : 0 < y := hy
      dsimp only
      rw [gammaWeight,rpow_add py,rpow_add py,rpow_one,← sqrt_eq_rpow]
      ring
    _ = _ := by rw [q]; field_simp; ring

theorem energy_int {T : ℝ} (pt : 0 < T) : Integrable (energyAt T) standard := by
  by_contra h
  have e := energy_mean T
  rw [integral_undef h] at e
  linarith

theorem energy_tails {T : ℝ} (ht : T ≤ 15.01) (pt : 0 < T) :
    standard.real {v | 199 < energyAt T v} < 0.00001 ∧
    (∫ v, (if 199 < energyAt T v then energyAt T v else 0) ∂standard) < 0.003 := by
  have q := energy_law T (fun y => if 199 < y then 1 else 0)
  change (∫ v, {v | 199 < energyAt T v}.indicator (1 : Space → ℝ) v ∂standard) = _ at q
  rw [integral_indicator_one (measurableSet_lt measurable_const (by unfold energyAt; fun_prop))] at q
  rw [q,energy_law T (fun y => if 199 < y then y else 0)]
  exact full_tails ht pt

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
