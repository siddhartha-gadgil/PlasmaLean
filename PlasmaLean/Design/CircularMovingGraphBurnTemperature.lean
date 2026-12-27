/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnRate
import Mathlib.Tactic.LinearCombination

/-! # Kinetic temperature of the fuel remaining after velocity-dependent burn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem minus {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

omit [IsProbabilityMeasure μ] in
private theorem plus {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

/-- A supporting affine function of the survival fraction. The two errors
are a square and a multiple of (u - 0.42)(1 - u). -/
private theorem energy_lower (K u : ℝ) (hu : u ∈ Icc (0.42 : ℝ) 1) :
    0.8645 * (K - 22.5) - 0.00665 * (K - 22.5)^2 +
      ((5.4 * 0.0266 + 0.309) * u - (0.8645^2 - 0.42)) / 0.0266 ≤
      K * u - 17.1 * u := by
  have s := sq_nonneg (0.0133 * (K - 22.5) + (u - 0.8645))
  have p := mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)
  linear_combination (1/0.0266) * s + (1/0.0266) * p

/-- The measure is the single-species launch probability, K is in keV,
u is the surviving fraction. The conclusion uses the actual mean kinetic
energy of the survivors. Isotropy is needed to read this as temperature. -/
theorem fuel_temperature {K u : X → ℝ}
    (ik : Integrable K μ) (iv : Integrable (fun x => (K x - 22.5)^2) μ)
    (mean : (∫ x, K x ∂μ) = 22.5) (variance : (∫ x, (K x - 22.5)^2 ∂μ) ≤ 340)
    (mu : Measurable u) (bound : ∀ᵐ x ∂μ, u x ∈ Icc (0.42 : ℝ) 1)
    (stock : 0.8645 ≤ ∫ x, u x ∂μ) :
    11.4 < 2/3 * ((∫ x, K x * u x ∂μ) / (∫ x, u x ∂μ)) := by
  have ub : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := bound.mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [hx.1] : 0 ≤ u x)]
    exact hx.2
  have iu := Integrable.of_bound mu.aestronglyMeasurable _ ub
  have ip := ik.mul_bdd mu.aestronglyMeasurable ub
  have ia := (minus ik (integrable_const (22.5:ℝ))).const_mul (0.8645:ℝ)
  have ib := iv.const_mul (0.00665:ℝ)
  have ic := (minus (iu.const_mul (5.4 * 0.0266 + 0.309 : ℝ))
    (integrable_const (0.8645^2 - 0.42 : ℝ))).div_const 0.0266
  have z := integral_mono_ae (plus (minus ia ib) ic) (minus ip (iu.const_mul 17.1))
    (bound.mono fun x hx => energy_lower (K x) (u x) hx)
  rw [integral_add (minus ia ib) ic, integral_sub ia ib, integral_sub ip (iu.const_mul 17.1)] at z
  simp only [integral_const_mul, integral_div,
    integral_sub ik (integrable_const _),
    integral_sub (iu.const_mul _) (integrable_const _),
    integral_const,probReal_univ,one_smul,mean] at z
  norm_num at z
  have p : 0 < ∫ x, u x ∂μ := by linarith only [stock]
  have h : 17.1 < (∫ x, K x * u x ∂μ)/(∫ x, u x ∂μ) :=
    (lt_div_iff₀ p).mpr (by linarith only [stock,variance,z])
  linarith only [h]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
