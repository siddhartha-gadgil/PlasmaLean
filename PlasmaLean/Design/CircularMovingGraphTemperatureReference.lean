/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTemperature
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Calibration of the reference Maxwellian temperature -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Flights
open Set Fields MeasureTheory Real
open scoped ENNReal

private theorem velocity_integral (β : ℝ) (en : Bool) :
    (velocityLaw β en).real univ =
      ∫ v : Space, (if en then ‖v‖^2 else 1)*exp (-β*‖v‖^2) := by
  let g := fun v : Space => Liouville.weight β en (‖v‖^2)
  have mg : Measurable g := (Liouville.measurable_weight β en).comp (by fun_prop)
  have fin : ∀ᵐ v ∂(volume : Measure Space), g v < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e := integral_withDensity_eq_integral_toReal_smul mg fin (fun _ => (1:ℝ))
  rw [integral_const,smul_eq_mul,mul_one] at e
  refine e.trans (integral_congr_ae (ae_of_all _ fun v => ?_))
  simp only [g,Liouville.weight,smul_eq_mul,mul_one]
  rw [ENNReal.toReal_ofReal]
  split <;> positivity

private theorem radial_ratio {β : ℝ} (pb : 0 < β) :
    (∫ x in Ioi (0:ℝ), x^2 * (x^2 * exp (-β * x^2))) =
    (3 / (2*β)) * (∫ x in Ioi (0:ℝ), x^2 * exp (-β * x^2)) := by
  have g (q : ℕ) : (∫ x in Ioi (0:ℝ), x^q * exp (-β * x^2)) =
      β ^ (-((q:ℝ) + 1) / 2) * (1/2) * Gamma (((q:ℝ)+1)/2) := by
    simpa only [rpow_natCast,rpow_two] using integral_rpow_mul_exp_neg_mul_rpow
      (p := 2) (q := q) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) q]) pb
  simp_rw [show ∀ x : ℝ, x^2 * (x^2 * exp (-β * x^2)) = x^4 * exp (-β * x^2) from
    fun x => by ring]
  rw [g,g]
  norm_num
  rw [show (5:ℝ)/2 = 3/2 + 1 by norm_num,Gamma_add_one (by norm_num),
    show -((3:ℝ)/2+1) = -(3/2) - 1 by ring,rpow_sub pb,rpow_one]
  ring

theorem velocity_ratio {β : ℝ} (pb : 0 < β) :
    (velocityLaw β true).real univ = (3 / (2*β)) * (velocityLaw β false).real univ := by
  rw [velocity_integral,velocity_integral]
  simp only [ite_true,Bool.false_eq_true,ite_false,one_mul]
  rw [integral_fun_norm_addHaar volume (fun x => x^2 * exp (-β*x^2)),
      integral_fun_norm_addHaar volume (fun x => exp (-β*x^2))]
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  simp only [dim, Nat.reduceSub,smul_eq_mul,nsmul_eq_mul,radial_ratio pb]
  ring

theorem referenceTemp_eq {β : ℝ} (pb : 0 < β) :
    referenceTemp β = 1 / (2*β) := by
  have pos := (velocity_total pb false).2
  rw [referenceTemp,velocity_ratio pb]
  field_simp

end PlasmaLean.Circular.Construction.Flow.Persist.Flights
