/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelLaunchMoments

/-! # Pointwise comparison of physical alpha excess and its square -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

/-- Pointwise first-moment comparison. The physical remainder is needed only
where there is a nonzero accepted rate. -/
theorem first_le (hc : c ∈ Icc 52000 52002) (pt : 0 < θ) (p : Space × Space) :
    kernel c θ p*(ξ θ p-60) ≤ firstPoly θ p := by
  have d : 0 < Bosch.D := by norm_num [Bosch.D]
  have t : 0 < Bosch.Tm := by norm_num [Bosch.Tm]
  obtain ⟨k,u,_⟩ := sandwich hc pt p
  have l : 0 ≤ affineMean θ p-60+0.025 := by
    have x : 0 ≤ E₀ θ p := by unfold E₀ relative; positivity
    have z : 0 ≤ Z θ p := by unfold Z comE center; positivity
    unfold affineMean
    linarith only [x,z]
  calc
    _ ≤ kernel c θ p*(affineMean θ p-60+0.025) := by
      by_cases h : kernel c θ p = 0
      · simp only [h,zero_mul,le_refl]
      exact mul_le_mul_of_nonneg_left (by linarith only [(H_active pt h).2.2]) k
    _ ≤ plus θ p*(affineMean θ p-60+0.025) := mul_le_mul_of_nonneg_right u l
    _ = firstPoly θ p := by unfold firstPoly affineMean offset; ring

/-- Young's inequality with the physical error 0.4 and a cost of 25 percent. -/
theorem young {x y : ℝ} (e : x-y ∈ Icc (-0.4:ℝ) 0.025) :
    x^2 ≤ 1.25*y^2+0.8 := by
  have h : (x-y)^2 ≤ 0.4^2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4),abs_le]
    exact ⟨e.1,e.2.trans (by norm_num)⟩)
  nlinarith only [h,sq_nonneg (2*(x-y)-y/2)]

/-- The squared affine expression has a separable upper polynomial on the
exact support of the majorant. -/
theorem second_envelope (θ : ℝ) (p : Space × Space) :
    plus θ p*(1.25*(affineMean θ p-pivot θ)^2+0.8) ≤ secondPoly θ p := by
  have b : plus θ p*((E₀ θ p-45)^2) ≤ plus θ p*37^2 := by
    by_cases h : plus θ p = 0
    · simp only [h,zero_mul,le_refl]
    obtain ⟨l,u⟩ := plus_support θ p h
    have q := ((steps θ).2.2 p).1
    apply mul_le_mul_of_nonneg_left _ (q.1.trans q.2)
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 37),abs_le]
    constructor <;> linarith only [l,u]
  unfold affineMean pivot secondPoly centeredZ offset
  linarith only [b]

/-- Second central moment, with the relative-energy cross term kept signed. -/
theorem second_le (hc : c ∈ Icc 52000 52002) (pt : 0 < θ) (p : Space × Space) :
    kernel c θ p*(ξ θ p-pivot θ)^2 ≤ secondPoly θ p := by
  obtain ⟨k,u,_⟩ := sandwich hc pt p
  refine le_trans ?_ (second_envelope θ p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
  by_cases h : kernel c θ p = 0
  · simp only [h,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ k
  apply young
  rw [sub_sub_sub_cancel_right]
  exact (H_active pt h).2

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
