/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFlight
public import PlasmaLean.Design.CircularMovingGraphTemperatureReference
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Maxwellian velocities and the pressure tensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

open Flights
/-- The full mass of the unnormalized Maxwellian. -/
def gasZ (β : ℝ) := (velocityLaw β false).real univ

/-- Probability density of velocities for inverse squared speed β. -/
def gasMax (β : ℝ) (v : Space) := Real.exp (-β*‖v‖^2) / gasZ β

private theorem gas_integral (β : ℝ) (en : Bool) :
    (∫ v : Space, (if en then ‖v‖^2 else 1)*Real.exp (-β*‖v‖^2)) =
      (velocityLaw β en).real univ := by
  let g := fun v : Space => Liouville.weight β en (‖v‖^2)
  have mg : Measurable g := (Liouville.measurable_weight β en).comp (by fun_prop)
  have fin : ∀ᵐ v ∂(volume : Measure Space), g v < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e := integral_withDensity_eq_integral_toReal_smul mg fin (fun _ => (1:ℝ))
  rw [integral_const,smul_eq_mul,mul_one] at e
  refine (e.trans (integral_congr_ae (ae_of_all _ fun v => ?_))).symm
  simp only [g,Liouville.weight,smul_eq_mul,mul_one]
  rw [ENNReal.toReal_ofReal]
  split <;> positivity

variable {β : ℝ}
theorem gasZ_pos (p : 0 < β) : 0 < gasZ β := (velocity_total p false).2

theorem gasMax_mass (p : 0 < β) : ∫ v, gasMax β v = 1 := by
  have e := gas_integral β false
  simp only [Bool.false_eq_true, ite_false,one_mul] at e
  unfold gasMax
  rw [integral_div,e]
  exact div_self (gasZ_pos p).ne'

theorem gasMax_energy (p : 0 < β) :
    ∫ v, ‖v‖^2 * gasMax β v = 3 / (2*β) := by
  have e := gas_integral β true
  simp only [ite_true] at e
  simp_rw [gasMax,← mul_div_assoc]
  rw [integral_div,e,velocity_ratio p]
  exact mul_div_cancel_right₀ _ (gasZ_pos p).ne'

theorem gasMax_int (p : 0 < β) : Integrable (gasMax β) := by
  by_contra h
  have e := gasMax_mass p
  rw [integral_undef h] at e
  exact zero_ne_one e

theorem gasMax_second (p : 0 < β) :
    Integrable (fun v => ‖v‖^2 * gasMax β v) := by
  by_contra h
  have e := gasMax_energy p
  rw [integral_undef h] at e
  exact (show 0 < 3 / (2*β) by positivity).ne e


theorem gasMax_pos (p : 0 < β) (v : Space) : 0 < gasMax β v :=
  div_pos (Real.exp_pos _) (gasZ_pos p)

private theorem gasMax_d (β : ℝ) (v : Space) :
    HasFDerivAt (gasMax β) ((-2*β*gasMax β v) • innerSL ℝ v) v := by
  unfold gasMax
  simp_rw [div_eq_mul_inv]
  convert ((((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (-β)).exp).mul_const
    (gasZ β)⁻¹) using 1
  ext u
  simp [two_smul]
  ring

theorem gasMax_pair (p : 0 < β) (a b : Space) :
    Integrable (fun v => ⟪a,v⟫ * ⟪b,v⟫ * gasMax β v) := by
  have c : Continuous (fun v => ⟪a,v⟫ * ⟪b,v⟫ * gasMax β v) := by
    unfold gasMax
    fun_prop
  apply ((gasMax_second p).const_mul (‖a‖*‖b‖)).mono' c.aestronglyMeasurable
  apply ae_of_all
  intro v
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (gasMax_pos p v)]
  calc
    _ ≤ (‖a‖*‖v‖)*(‖b‖*‖v‖)*gasMax β v :=
      mul_le_mul_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)) (gasMax_pos p v).le
    _ = _ := by ring

/-- The covariance is the identity scaled by (2β)⁻¹. -/
theorem gasMax_tensor (p : 0 < β) (a b : Space) :
    (∫ v, ⟪a,v⟫ * ⟪b,v⟫ * gasMax β v) = ⟪a,b⟫/(2*β) := by
  have e (v : Space) : fderiv ℝ (gasMax β) v b = -2*β*gasMax β v * ⟪b,v⟫ := by
    rw [(gasMax_d β v).fderiv]
    simp [real_inner_comm b v]
  have h : Integrable (fun v => innerSL ℝ a v * gasMax β v) := by
    have i := ((gasMax_int p).add (gasMax_second p)).const_mul ‖a‖
    refine i.mono' ((innerSL ℝ a).continuous.aestronglyMeasurable.mul
      (gasMax_int p).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply,innerSL_apply_apply,Real.norm_eq_abs,abs_mul,
      abs_of_pos (gasMax_pos p v)]
    calc
      _ ≤ (‖a‖*(1+‖v‖^2))*gasMax β v := by
        apply mul_le_mul_of_nonneg_right _ (gasMax_pos p v).le
        apply (abs_real_inner_le_norm a v).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        nlinarith [sq_nonneg (‖v‖-1)]
      _ = _ := by ring
  have eq (v : Space) : innerSL ℝ a v * fderiv ℝ (gasMax β) v b =
      (-2*β)*(⟪a,v⟫ * ⟪b,v⟫ * gasMax β v) := by
    rw [e,innerSL_apply_apply]
    ring
  have d : Integrable (fun v => innerSL ℝ a v * fderiv ℝ (gasMax β) v b) := by
    simp_rw [eq]
    exact (gasMax_pair p a b).const_mul _
  have r := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := innerSL ℝ a) (g := gasMax β) (v := b)
    (by simp only [ContinuousLinearMap.fderiv]; exact (gasMax_int p).const_mul _) d h
    (fun _ _ => (innerSL ℝ a).differentiableAt) (fun v _ => (gasMax_d β v).differentiableAt)
  simp_rw [eq,ContinuousLinearMap.fderiv,innerSL_apply_apply] at r
  rw [integral_const_mul,integral_const_mul,gasMax_mass p] at r
  rw [eq_div_iff (by positivity)]
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
