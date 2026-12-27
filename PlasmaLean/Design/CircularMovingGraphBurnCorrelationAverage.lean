/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCorrelationRotation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-! # Gaussian correlation under independent rotations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace



def mixMean (t : ℝ) (f : Space → ℝ) (x : Space) :=
  ∫ y, f (t • x + √(1-t^2) • y) ∂standard

variable {f g : Space → ℝ} {t : ℝ}

theorem mixMean_meas (mf : Measurable f) (t : ℝ) : Measurable (mixMean t f) := by
  exact ((show Measurable (fun p : Space × Space => f (t • p.1 + √(1-t^2) • p.2)) by
    fun_prop).stronglyMeasurable.integral_prod_right' (ν := standard)).measurable

theorem mix_unit (ht : t^2 ≤ 1) : t^2 + √(1-t^2)^2 = 1 := by
  rw [sq_sqrt (sub_nonneg.mpr ht)]
  ring

theorem mix_integrable (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (mg : Measurable g) (sg : Integrable (fun x => g x ^ 2) standard)
    (ht : t^2 ≤ 1) :
    Integrable (fun p : Space × Space => f p.1 * g (t • p.1 + √(1-t^2) • p.2))
      (standard.prod standard) := by
  have fi : MemLp (fun p : Space × Space => f p.1) 2 (standard.prod standard) :=
    (memLp_two_iff_integrable_sq (mf.comp measurable_fst).aestronglyMeasurable).mpr
      (measurePreserving_fst.integrable_comp_of_integrable sf)
  have gi : MemLp (fun p : Space × Space => g (t • p.1 + √(1-t^2) • p.2)) 2 (standard.prod standard) :=
    (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; fun_prop)).mpr
      ((mix_preserves (mix_unit ht)).integrable_comp_of_integrable sg)
  exact fi.integrable_mul gi

theorem mixMean_sq (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (ht : t^2 ≤ 1) : Integrable (fun x => mixMean t f x ^ 2) standard := by
  have h := (mix_preserves (mix_unit ht)).integrable_comp_of_integrable sf
  apply h.integral_prod_left.mono' ((mixMean_meas mf t).pow_const 2).aestronglyMeasurable
  filter_upwards [h.prod_right_ae] with x hx
  let g := fun y : Space => f (t • x + √(1-t^2) • y)
  have hg : MemLp g 2 standard :=
    (memLp_two_iff_integrable_sq (by apply Measurable.aestronglyMeasurable; unfold g; fun_prop)).mpr hx
  have hle := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg (memLp_const (1:ℝ))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa [g,mixMean] using hle

theorem mixMean_symm (mf : Measurable f) (sf : Integrable (fun x => f x ^ 2) standard)
    (mg : Measurable g) (sg : Integrable (fun x => g x ^ 2) standard)
    (ht : t^2 ≤ 1) :
    (∫ x, f x * mixMean t g x ∂standard) = ∫ x, mixMean t f x * g x ∂standard := by
  let R := reflectPair t (√(1-t^2))
  let A := fun p : Space × Space => f p.1 * g (R p).1
  have hR := reflectPair_preserves (mix_unit ht)
  have ma : Measurable A := (mf.comp measurable_fst).mul (mg.comp (measurable_fst.comp hR.measurable))
  have ia : Integrable A (standard.prod standard) := mix_integrable mf sf mg sg ht
  have ib := hR.integrable_comp_of_integrable ia
  have e := integral_map (μ := standard.prod standard) hR.measurable.aemeasurable ma.aestronglyMeasurable
  rw [hR.map_eq,integral_prod _ ia] at e
  change _ = ∫ p, (A ∘ R) p ∂standard.prod standard at e
  rw [integral_prod _ ib] at e
  simp only [A,R,Function.comp_apply,reflectPair_twice (mix_unit ht),integral_const_mul,
    integral_mul_const] at e
  exact e
