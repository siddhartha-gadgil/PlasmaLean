/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.LinearCombination
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! # Gaussian Ornstein–Uhlenbeck velocity kicks -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Independent Maxwellian refresh with persistence factor r. -/
def ouKick (θ r : ℝ) (ν : Measure E) : Measure E :=
  (ν.prod (multivariateGaussian (0 : E) (θ • 1))).map
    (fun p => r • p.1 + Real.sqrt (1-r^2) • p.2)

instance ouKick_prob (θ r : ℝ) (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ouKick θ r ν) :=
  ⟨by rw [ouKick,Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

/-- Adding independent noise and pushing forward cannot increase relative entropy. -/
theorem ouKick_kl (θ r : ℝ) (ν η : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    klDiv (ouKick θ r ν) (ouKick θ r η) ≤ klDiv ν η := by
  unfold ouKick
  refine (klDiv_map_le _ _ (by fun_prop)).trans_eq ?_
  simpa only [Measure.compProd_const] using klDiv_compProd_left ν η
    (Kernel.const E (multivariateGaussian (0 : E) (θ • 1)))

/-- The current is multiplied by r. -/
theorem ouKick_mean (θ r : ℝ) (ν : Measure E) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) : Integrable id (ouKick θ r ν) ∧
    (∫ y, y ∂ouKick θ r ν) = r • ∫ y, y ∂ν := by
  let γ := multivariateGaussian (0 : E) (θ • 1)
  have a : Integrable (fun p : E × E => r • p.1) (ν.prod γ) := (hν.comp_fst γ).smul r
  have b : Integrable (fun p : E × E => Real.sqrt (1-r^2) • p.2) (ν.prod γ) :=
    ((show Integrable id γ from IsGaussian.integrable_id).comp_snd ν).smul (Real.sqrt (1-r^2))
  unfold ouKick
  constructor
  · rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact a.add b
  rw [integral_map (by fun_prop) (by fun_prop),integral_add a b,integral_smul,integral_smul]
  rw [integral_fun_fst (fun x : E => x),integral_fun_snd (fun x : E => x)]
  simp [γ]

private theorem ouKick_char (θ r : ℝ) (ν : Measure E) [IsProbabilityMeasure ν] (t : E) :
    charFun (ouKick θ r ν) t = charFun ν (r • t) *
      charFun (multivariateGaussian (0 : E) (θ • 1)) (Real.sqrt (1-r^2) • t) := by
  simp only [ouKick,charFun_apply]
  rw [integral_map (by fun_prop) (by fun_prop),← integral_prod_mul]
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,
    Complex.ofReal_add,add_mul,Complex.exp_add]

/-- An isotropic Maxwellian keeps its temperature while its centre contracts. -/
theorem ouKick_gaussian {θ r : ℝ} (pθ : 0 < θ) (hr : r^2 ≤ 1) (a : E) :
    ouKick θ r (multivariateGaussian a (θ • 1)) = multivariateGaussian (r • a) (θ • 1) := by
  have h : (θ • (1 : Matrix ι ι ℝ)).PosSemidef := (Matrix.PosDef.one.smul pθ).posSemidef
  apply Measure.ext_of_charFun
  funext t
  rw [ouKick_char,charFun_multivariateGaussian h,charFun_multivariateGaussian h,
    charFun_multivariateGaussian h,← Complex.exp_add]
  simp only [inner_zero_right,real_inner_smul_left,real_inner_smul_right,WithLp.ofLp_smul,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,Complex.ofReal_zero,
    Complex.ofReal_mul]
  have z : (Real.sqrt (1-r^2) : ℂ)^2 = 1-(r:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hr)
  apply congrArg Complex.exp
  linear_combination -(↑(t.ofLp ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ)).mulVec t.ofLp)) : ℂ) / 2 * z

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
