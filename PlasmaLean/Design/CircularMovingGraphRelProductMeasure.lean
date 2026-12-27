/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelLedger
public import PlasmaLean.Design.CircularMovingGraphRelIsotropic


/-! # Finite production measures and their exponential time convolution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

namespace Emitter

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {out : Z → Space} {b : Z → ℝ} {t : ℝ} {a : ℝ}

def cloud (μ : Measure Z) (out : Z → Space) (b : Z → ℝ) : Measure Space :=
  (μ.withDensity (fun z => ENNReal.ofReal (b z))).map out


theorem cloud_finite {C : ℝ} (hb : ∀ᵐ z ∂μ, b z ≤ C) :
    IsFiniteMeasure (cloud μ out b) := by
  let : IsFiniteMeasure (μ.withDensity fun z => ENNReal.ofReal (b z)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ]
    exact lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_of_ae hb).mono
      fun _ hx => ENNReal.ofReal_le_ofReal hx))
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  exact Measure.isFiniteMeasure_map _ _

omit [IsFiniteMeasure μ] in
theorem cloud_test (mo : Measurable out) (mb : Measurable b)
    (hb : ∀ᵐ z ∂μ, 0 ≤ b z) {φ : Space → ℝ} (m : Measurable φ) :
    (∫ p, φ p ∂cloud μ out b) = ∫ z, φ (out z)*b z ∂μ := by
  rw [cloud,integral_map mo.aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul mb.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hb.mono fun z hz => by
    dsimp only
    rw [smul_eq_mul,ENNReal.toReal_ofReal hz,mul_comm])

structure Source (out : Z → Space) (g : ℝ → Z → ℝ) : Prop where
  momentum : Measurable out
  meas : ∀ s, Measurable (g s)
  cont : ∀ z, Continuous fun s => g s z
  capped : ∀ s z, g s z ∈ Icc (0:ℝ) 1

def store (μ : Measure Z) (out : Z → Space) (g : ℝ → Z → ℝ) (a t : ℝ) :=
  cloud ((volume.restrict (Ioc (0:ℝ) t)).prod μ) (fun z => out z.2)
    (fun z => exp (a*(z.1-t)) * g z.1 z.2)

variable {g : ℝ → Z → ℝ}

theorem Source.finite (s : Source out g) (pa : 0 ≤ a) :
    IsFiniteMeasure (store μ out g a t) := by
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) t)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  apply cloud_finite (C := 1)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc (0:ℝ) t)) (ν := μ)).ae (ae_restrict_mem measurableSet_Ioc)] with z hz
  exact (mul_le_of_le_one_left (s.capped _ _).1 (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos pa (sub_nonpos.mpr hz.2)))).trans (s.capped _ _).2

variable {φ : Space → ℝ} {B : ℝ}

def ActiveBound (out : Z → Space) (g : ℝ → Z → ℝ) (φ : Space → ℝ) (B : ℝ) :=
  ∀ r z, g r z ≠ 0 → ‖φ (out z)‖ ≤ B

theorem ActiveBound.mul (p : ActiveBound out g φ B) (pb : 0 ≤ B)
    (s : Source out g) (r : ℝ) (z : Z) : ‖φ (out z)*g r z‖ ≤ B := by
  by_cases h : g r z = 0
  · simpa [h] using pb
  rw [norm_mul,Real.norm_of_nonneg (s.capped _ _).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (s.capped _ _).2).trans (p r z h)

theorem Source.source_cont (s : Source out g) (m : Measurable φ)
    (pb : 0 ≤ B) (b₀ : ActiveBound out g φ B) :
    Continuous (fun r => ∫ p, φ p ∂cloud μ out (g r)) := by
  simp_rw [fun r => cloud_test s.momentum (s.meas r)
    (μ := μ) (ae_of_all _ fun z => (s.capped r z).1) m]
  exact continuous_of_dominated (fun r => ((m.comp s.momentum).mul (s.meas r)).aestronglyMeasurable)
    (fun r => ae_of_all _ (b₀.mul pb s r)) (integrable_const _) (ae_of_all _ fun z =>
      continuous_const.mul (s.cont z))

theorem Source.formula (s : Source out g) (pa : 0 ≤ a) (m : Measurable φ)
    (pb : 0 ≤ B) (b₀ : ActiveBound out g φ B) (ht : 0 ≤ t) :
    (∫ p, φ p ∂store μ out g a t) =
    exp (-(a*t)) * ∫ r in (0:ℝ)..t, exp (a*r) * ∫ p, φ p ∂cloud μ out (g r) := by
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) t)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have mg : Measurable (fun z : ℝ × Z => g z.1 z.2) :=
    measurable_uncurry_of_continuous_of_measurable s.cont s.meas
  have mw : Measurable (fun z : ℝ × Z => exp (a*(z.1-t)) * g z.1 z.2) :=
    Measurable.mul (by fun_prop) mg
  have o : Measurable (fun z : ℝ × Z => out z.2) := s.momentum.comp measurable_snd
  have j : Integrable (fun z : ℝ × Z => φ (out z.2) * (exp (a*(z.1-t)) * g z.1 z.2))
      ((volume.restrict (Ioc (0:ℝ) t)).prod μ) := by
    refine Integrable.of_bound ((m.comp o).mul mw).aestronglyMeasurable B ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc (0:ℝ) t))
      (ν := μ)).ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    rw [mul_left_comm,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos pa (sub_nonpos.mpr hz.2)))).trans (b₀.mul pb s _ _)
  rw [store,cloud_test o mw (ae_of_all _ fun z => mul_nonneg (exp_pos _).le
    (s.capped _ _).1) m,integral_prod _ j,intervalIntegral.integral_of_le ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [cloud_test s.momentum (s.meas r) (ae_of_all _ fun z => (s.capped _ _).1) m,
    ← mul_assoc,← exp_add,show -(a*t)+a*r = a*(r-t) by ring,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun z => mul_left_comm _ _ _)

end Emitter
end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
