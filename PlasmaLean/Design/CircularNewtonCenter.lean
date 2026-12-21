/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonVariation


/-! # Mean constraints and a quantitative denominator for the pressure step -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open MeasureTheory

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

/-- A complex perturbation of a real, strictly positive twist coefficient
has a mean separated from zero. -/
theorem mean_lower {D : α → ℂ} (hd : Integrable D μ) {seed : α → ℝ}
    {m : ℝ} (pos : 0 < m) (lower : ∀ᵐ x ∂μ, m ≤ seed x)
    (close : ∀ᵐ x ∂μ, ‖D x - (seed x : ℂ)‖ ≤ m/2) :
    m/2 ≤ ‖∫ x, D x ∂μ‖ ∧ (∫ x, D x ∂μ) ≠ 0 := by
  have lb : ∀ᵐ x ∂μ, m/2 ≤ Complex.reCLM (D x) := by
    filter_upwards [lower,close] with x hx he
    have b := (Complex.abs_re_le_norm (D x - (seed x : ℂ))).trans he
    simp only [Complex.sub_re,Complex.ofReal_re] at b
    change m/2 ≤ (D x).re
    linarith [(abs_le.mp b).1]
  have hr := integral_mono_ae (integrable_const (m/2)) (Complex.reCLM.integrable_comp hd) lb
  rw [integral_const,probReal_univ,one_smul,Complex.reCLM.integral_comp_comm hd] at hr
  have hn := hr.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact ⟨hn,norm_pos_iff.mp ((half_pos pos).trans_le hn)⟩

def twistCoeff (j : JetData) := j.Hpp / j.J^2
def source (j : JetData) (va : ℂ) := j.R/j.J + j.Hpp*va/j.J^2
def beta (j : α → JetData) (va : α → ℂ) :=
  -(∫ x, source (j x) (va x) ∂μ) / (∫ x, twistCoeff (j x) ∂μ)
def kappa (j : α → JetData) (freq b : ℂ) :=
  -(∫ x, (j x).E ∂μ) - freq*b

theorem centered (j : α → JetData) (va : α → ℂ) (freq : ℂ)
    (he : Integrable (fun x => (j x).E) μ)
    (hd : Integrable (fun x => twistCoeff (j x)) μ)
    (hs : Integrable (fun x => source (j x) (va x)) μ)
    (nz : (∫ x, twistCoeff (j x) ∂μ) ≠ 0) :
    let b := beta μ j va
    let c := kappa μ j freq b
    (∫ x, -(j x).E - c - freq*b ∂μ) = 0 ∧
    (∫ x, (j x).R/(j x).J + (j x).Hpp*(va x + b)/(j x).J^2 ∂μ) = 0 := by
  intro b c
  constructor
  · have hneg : Integrable (fun x => -(j x).E) μ := he.neg
    have hsub : Integrable (fun x => -(j x).E - c) μ := hneg.sub (integrable_const c)
    rw [integral_sub hsub (integrable_const (freq*b)),
      integral_sub hneg (integrable_const c),integral_neg]
    simp only [integral_const,probReal_univ,one_smul,c,kappa]
    ring
  · have eq (x) : (j x).R/(j x).J + (j x).Hpp*(va x + b)/(j x).J^2 =
        source (j x) (va x) + b • twistCoeff (j x) := by
      unfold source twistCoeff
      rw [smul_eq_mul]
      ring
    simp_rw [eq]
    have hsm : Integrable (fun x => b • twistCoeff (j x)) μ := hd.smul b
    rw [integral_add hs hsm,integral_smul,smul_eq_mul]
    unfold b beta
    rw [div_mul_cancel₀ _ nz,add_neg_cancel]

end PlasmaLean.Circular.CoilControl.Newton
