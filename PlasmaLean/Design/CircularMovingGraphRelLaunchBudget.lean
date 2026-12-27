/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunchBounds

/-! # The physical launch-weighted alpha budget at the calibrated cut law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

/-- Both transfers under the cut law, before dividing by the actual event
mass. Only the launch normalization is charged. -/
theorem weighted_bounds (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    let μ := (law ht).prod (law ht)
    (∫ p, kernel c θ p*(ξ θ p-60) ∂μ) ≤ 75/(0.99999*0.99999) ∧
    (∫ p, kernel c θ p*(ξ θ p-pivot θ)^2 ∂μ) ≤ 888/(0.99999*0.99999) := by
  let d := window_filter.cut ht
  have pt : 0 < θ := by linarith only [ht.1]
  have b (p) : 0 ≤ kernel c θ p := (sandwich hc pt p).1
  obtain ⟨a,l⟩ := firstPoly_int ht
  obtain ⟨i,u⟩ := secondPoly_int ht
  exact ⟨d.pair_upper d a
    (fun p => mul_nonneg (b p) (sub_nonneg.mpr ((excess θ).2 p).1))
    (first_le hc pt) (by norm_num) l,
    d.pair_upper d i (fun p => mul_nonneg (b p) (sq_nonneg _))
      (second_le hc pt) (by norm_num) u⟩

/-- The same physical kernel integrates the two excess moments at launch. -/
theorem alpha_integrable (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    let μ := (law ht).prod (law ht)
    Integrable (kernel c θ) μ ∧
    Integrable (fun p => kernel c θ p*ξ θ p) μ ∧
    Integrable (fun p => kernel c θ p*(ξ θ p-pivot θ)^2) μ := by
  let μ := (law ht).prod (law ht)
  obtain ⟨m,b⟩ := excess θ
  have i : Integrable (kernel c θ) μ := by
    by_contra h
    have r : 2.549 < ∫ p, kernel c θ p ∂μ := lower_mean hc ht
    rw [integral_undef h] at r
    norm_num at r
  have e (p) : |ξ θ p| ≤ 400 :=
    (abs_of_nonneg (by linarith only [(b p).1] : 0 ≤ ξ θ p)).trans_le (b p).2
  refine ⟨i,i.mul_bdd m.aestronglyMeasurable (c := 400) (ae_of_all _ fun p => ?_),
    i.mul_bdd ((m.sub measurable_const).pow_const 2).aestronglyMeasurable
      (c := (400+|pivot θ|)^2) (ae_of_all _ fun p => ?_)⟩
  · rw [Real.norm_eq_abs]
    exact e p
  · rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (e p) le_rfl)) 2

/-- N-472 §5, with both errors compared to the actual event count. The second
bound uses a fixed centre and therefore also bounds the corresponding variance. -/
theorem alpha_budget (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01) :
    let μ := (law ht).prod (law ht)
    (∫ p, kernel c θ p*ξ θ p ∂μ) ≤ 90*(∫ p, kernel c θ p ∂μ) ∧
    (∫ p, kernel c θ p*(ξ θ p-pivot θ)^2 ∂μ) ≤ 350*(∫ p, kernel c θ p ∂μ) := by
  obtain ⟨l,u⟩ := weighted_bounds hc ht
  obtain ⟨i,j,_⟩ := alpha_integrable hc ht
  have m := lower_mean hc ht
  simp_rw [mul_sub] at l
  rw [integral_sub j (i.mul_const 60),integral_mul_const] at l
  constructor <;> linarith only [l,u,m]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
