/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffParity
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The even Maxwell propagator and longitudinal correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

open Kernel
theorem sine_le (ξ : Space) (r : ℝ) : ‖(sine ξ r:ℂ)‖ ≤ |r| := by
  rw [Complex.norm_real,Real.norm_eq_abs,sine,abs_div]
  by_cases p : ξ = 0
  · simp [p,freq]
  rw [abs_of_pos (nonzero p),div_le_iff₀ (nonzero p),mul_comm |r|]
  simpa [abs_mul,abs_of_pos (nonzero p)] using (Real.abs_sin_le_abs (x:=freq ξ*r))

theorem sine_integral (ξ : Space) (t : ℝ) :
    (∫ r in (0:ℝ)..t, (sine ξ r:ℂ)) =
      ((1 - Real.cos (freq ξ * t)) / freq ξ ^ 2 : ℝ) := by
  by_cases p : ξ = 0
  · simp [p,sine,freq]
  have d (r : ℝ) : HasDerivAt (fun s => (1 - Real.cos (freq ξ * s))/freq ξ ^ 2)
      (sine ξ r) r := by
    have a : HasDerivAt (fun s : ℝ => freq ξ * s) (freq ξ) r := by
      simpa using (hasDerivAt_id' r).const_mul (freq ξ)
    have h := (nonzero p).ne'
    convert (a.cos.const_sub 1).div_const (freq ξ^2) using 1
    unfold sine
    field_simp
  have b : Continuous (sine ξ) := by unfold sine; fun_prop
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := sine ξ)
    (fun r _ => d r) (b.intervalIntegrable 0 t)
  simp only [intervalIntegral,integral_complex_ofReal,← Complex.ofReal_sub]
  simpa [intervalIntegral] using congrArg Complex.ofReal j


theorem even_mode {ξ : Space} (h : ξ ≠ 0) (u v w : Fiber)
    (d : w = symbol ξ (symbol ξ v) + (freq ξ)^2 • v) (t : ℝ) :
    (inner ℂ u (mode ξ (-t) v) + inner ℂ u (mode ξ t v)) / 2 =
      (Real.cos (freq ξ * t):ℂ) * inner ℂ u v +
      ∫ r in (0:ℝ)..t, (sine ξ r:ℂ) * inner ℂ u w := by
  rw [intervalIntegral.integral_mul_const,sine_integral,d,explicit h,explicit h,
    show sine ξ (-t) = -sine ξ t by simp [sine,neg_div],mul_neg,Real.cos_neg]
  simp only [inner_add_right,← Complex.coe_smul,inner_smul_right]
  push_cast
  have p := Complex.ofReal_ne_zero.mpr (nonzero h).ne'
  field_simp
  ring

theorem cosine_int (U V : State) (t : ℝ) :
    Integrable (fun ξ => (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier V ξ)) := by
  have m := L2.integrable_inner (𝕜:=ℂ) (fourier U) (fourier V)
  have c : Continuous (fun ξ => (Real.cos (freq ξ * t):ℂ)) := by unfold freq; fun_prop
  refine m.mono (c.aestronglyMeasurable.mul m.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

theorem sine_int (U W : State) (t : ℝ) :
    Integrable (Function.uncurry (fun r ξ => (sine ξ r:ℂ) * inner ℂ (fourier U ξ) (fourier W ξ)))
      ((volume.restrict (uIoc 0 t)).prod volume) := by
  have m := L2.integrable_inner (𝕜:=ℂ) (fourier U) (fourier W)
  have c : Measurable (fun p : ℝ × Space => (sine p.2 p.1:ℂ)) := by unfold sine freq; fun_prop
  have z : Integrable (fun x : ℝ => |x|) (volume.restrict (uIoc 0 t)) := ((continuous_abs.integrableOn_Icc (a:=min 0 t) (b:=max 0 t)).mono_set
    Ioc_subset_Icc_self)
  have : IsFiniteMeasure (volume.restrict (uIoc 0 t)) := by unfold uIoc; infer_instance
  refine (Integrable.mul_prod z m.norm).mono'
    (c.aestronglyMeasurable.mul (m.comp_snd _).aestronglyMeasurable) ?_
  filter_upwards with p
  simp only [Function.uncurry_def,norm_mul]
  exact mul_le_mul_of_nonneg_right (sine_le _ _) (norm_nonneg _)

theorem even_pair (U V W : State)
    (h : ∀ᵐ ξ, fourier W ξ = symbol ξ (symbol ξ (fourier V ξ)) + (freq ξ)^2 • fourier V ξ)
    (t : ℝ) :
    (inner ℂ (free t U) V + inner ℂ (free (-t) U) V) / 2 =
      (∫ ξ, (Real.cos (freq ξ * t):ℂ) * inner ℂ (fourier U ξ) (fourier V ξ)) +
      ∫ r in (0:ℝ)..t, ((r:ℂ)/(4*π)) * ∫ ω : Ray, inner ℂ U (moved (r • (ω:Space)) W) ∂sphereLaw := by
  simp_rw [pairing_sphere]
  rw [intervalIntegral_integral_swap (sine_int U W t),pairing,pairing,neg_neg,
    ← fourier.inner_map_map U,← fourier.inner_map_map U (free t V),
    free_spec,free_spec,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),← integral_div]
  have i : Integrable (fun ξ => ∫ r in (0:ℝ)..t, (sine ξ r:ℂ) *
      inner ℂ (fourier U ξ) (fourier W ξ)) := by
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact (sine_int U W t).integral_prod_right.smul _
  rw [← integral_add (cosine_int U V t) i]
  apply integral_congr_ae
  filter_upwards [nonzero_ae,h,act_ae (-t) (fourier V),act_ae t (fourier V)]
    with ξ p e a b
  rw [a,b]
  exact even_mode p _ _ _ e t

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
