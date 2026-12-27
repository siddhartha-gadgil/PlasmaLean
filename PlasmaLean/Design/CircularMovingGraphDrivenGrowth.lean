/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphDrivenWeight

/-! # Localization and the driven field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Driven
open Fields MeasureTheory Set Filter Topology Real Metric

abbrev times (T : ℝ) := volume.restrict (Icc 0 T)

def Retarded (a : Field) (T C : ℝ) (E : ℝ → Space → ℝ) : Prop :=
  ∀ᵐ t ∂times T, ∀ᵐ x, ∃ μ : ℝ → Measure Space,
    (∀ᵐ s ∂times t, Field.Kernel (μ s) x (T+2)) ∧
    a.f t x ≤ E t x + C * ∫ s in Icc 0 t, (t-s)*(∫ y, a.f s y ∂μ s)

variable {a : Field} {T C ε : ℝ} {E : ℝ → Space → ℝ}

def rate (C T : ℝ) := C*(T*exp (T+2))

theorem Retarded.step (r : Retarded a T C E) (pc : 0 ≤ C)
    (err : ∀ᵐ t ∂times T, ∀ᵐ x, weight x * E t x ≤ ε) :
    ∀ᵐ t ∂times T, a.peak t ≤ ε + rate C T * ∫ s in (0:ℝ)..t, a.peak s := by
  filter_upwards [r,err,ae_restrict_mem measurableSet_Icc] with t ht et t0
  apply a.peak_min
  filter_upwards [ht,et] with x h e
  obtain ⟨μ,k,b⟩ := h
  have p : 0 ≤ weight x := (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left b p).trans ?_
  rw [mul_add,mul_left_comm (weight x) C,rate,mul_assoc C,
    intervalIntegral.integral_of_le t0.1,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  apply add_le_add e
  apply mul_le_mul_of_nonneg_left _ pc
  rw [← integral_const_mul,← integral_const_mul (T*exp (T+2))]
  apply integral_mono_of_nonneg _ ((a.integrable t).const_mul _)
  · filter_upwards [k,ae_restrict_mem measurableSet_Icc] with s hs hst
    rw [mul_left_comm (weight x),mul_assoc T]
    exact mul_le_mul ((sub_le_self _ hst.1).trans t0.2) (a.average hs s)
      (mul_nonneg p (integral_nonneg (a.nonneg _))) (t0.1.trans t0.2)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact mul_nonneg p (mul_nonneg (sub_nonneg.mpr hs.2) (integral_nonneg (a.nonneg _)))

theorem Retarded.growth (r : Retarded a T C E) (pc : 0 ≤ C) (pt : 0 ≤ T) (pe : 0 ≤ ε)
    (err : ∀ᵐ t ∂times T, ∀ᵐ x, weight x * E t x ≤ ε) :
    ∀ᵐ t ∂times T, a.peak t ≤ ε*exp (rate C T*T) := by
  have k : 0 ≤ rate C T := by unfold rate; positivity
  have b := r.step pc err
  filter_upwards [b,ae_restrict_mem measurableSet_Icc] with t ht h
  refine (TauCeti.le_mul_exp_of_le_add_mul_integral (a.integrable T) k b h ht).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.2 k)) pe

end PlasmaLean.Circular.Construction.Flow.Persist.Driven
