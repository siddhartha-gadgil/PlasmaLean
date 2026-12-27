/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunchGaussian

/-! # Two degree-two moment estimates for the Gaussian comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- Compare the excess after subtracting its global lower bound 60. The
constant is therefore only 0.86 plus the upper comparison error 0.025. -/
def firstPoly (θ : ℝ) (p : Space × Space) :=
  (0.885+0.204*48.5)*plus θ p + 0.204*offset θ 48.5 p + 0.797*(plus θ p*Z θ p)

/-- Separable upper polynomial for the squared deviation. Centring at the
midpoint of the 8–82 keV support reduces the maximal relative offset to 37. -/
def secondPoly (θ : ℝ) (p : Space × Space) :=
  (0.8+1.25*0.204^2*37^2)*plus θ p +
    (1.25*0.797^2)*(plus θ p*(centeredZ θ p)^2) +
    (2*1.25*0.204*0.797)*(offset θ 45 p*centeredZ θ p)

variable {θ : ℝ}

/-- Integrating the two separated polynomials uses only linearity. -/
theorem triple {f g h : Space × Space → ℝ}
    (i : Integrable f pairLaw) (j : Integrable g pairLaw) (k : Integrable h pairLaw)
    (a b c : ℝ) :
    Integrable (fun p => a*f p+b*g p+c*h p) pairLaw ∧
    (∫ p, a*f p+b*g p+c*h p ∂pairLaw) =
      a*(∫ p, f p ∂pairLaw)+b*(∫ p, g p ∂pairLaw)+c*(∫ p, h p ∂pairLaw) := by
  have v : Integrable (fun p => a*f p+b*g p) pairLaw := (i.const_mul a).add (j.const_mul b)
  refine ⟨v.add (k.const_mul c),?_⟩
  rw [integral_add v (k.const_mul c),integral_add (i.const_mul a) (j.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul]

/-- The first polynomial uses the negative signed moment of the step function. -/
theorem firstPoly_int (ht : θ ∈ Icc (15:ℝ) 15.01) :
    Integrable (firstPoly θ) pairLaw ∧ (∫ p, firstPoly θ p ∂pairLaw) ≤ 75 := by
  have pt : 0 < θ := by linarith only [ht.1]
  obtain ⟨a,b,_⟩ := Z_columns pt
  obtain ⟨i,e⟩ := triple (step_int θ pairLaw).2 a b (0.885+0.204*48.5) 0.204 0.797
  refine ⟨i,e.trans_le ?_⟩
  rw [(Z_moments pt).1]
  have neg : (∫ p, offset θ 48.5 p ∂pairLaw) < -3.97 := (gaussian ht).2.2.2.2.2.2
  have u := (upperMass_range ht).2
  have bound := mul_le_mul u.le (show 3*θ/2 ≤ 22.515 by linarith only [ht.2])
    (by positivity) (by norm_num)
  unfold upperMass at u bound ⊢
  linarith only [neg,u,bound]

/-- The mixed term integrates to zero under the comparison measure. This
controls the second polynomial without assuming independent cut energies. -/
theorem secondPoly_int (ht : θ ∈ Icc (15:ℝ) 15.01) :
    Integrable (secondPoly θ) pairLaw ∧ (∫ p, secondPoly θ p ∂pairLaw) ≤ 888 := by
  have pt : 0 < θ := by linarith only [ht.1]
  obtain ⟨_,_,a,b⟩ := Z_columns pt
  obtain ⟨i,e⟩ := triple (step_int θ pairLaw).2 a b (0.8+1.25*0.204^2*37^2)
    (1.25*0.797^2) (2*1.25*0.204*0.797)
  refine ⟨i,e.trans_le ?_⟩
  rw [(Z_moments pt).2.1,(Z_moments pt).2.2]
  have u := (upperMass_range ht).2
  have bound := mul_le_mul u.le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pt.le ht.2 2) (by norm_num : (0:ℝ) ≤ 1.5))
    (by positivity) (by norm_num)
  unfold upperMass at u bound ⊢
  linarith only [u,bound]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
