/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Polar
public import PlasmaLean.Theory.Circular.AbsoluteAction

/-! # Quadratic dependence of the absolute action coefficient on launch data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Polar
open Set MeasureTheory Real

/-- The three interpolation weights are independent of the integration variable. -/
theorem quad_integral {a b : ℝ} {f : P → ℝ → ℝ}
    (hq : ∀ t ∈ uIcc a b, Quad (fun z => f z t))
    (hi : ∀ z, IntervalIntegrable (f z) volume a b) :
    Quad (fun z => ∫ t in a..b, f z t) := by
  intro z
  simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add ((hi (1,0)).const_mul _) ((hi (0,1)).const_mul _),
    ← intervalIntegral.integral_add
      (((hi (1,0)).const_mul _).add ((hi (0,1)).const_mul _)) ((hi (1,1)).const_mul _)]
  apply intervalIntegral.integral_congr
  intro t ht
  exact hq t ht z

/-- Under the launch-plane identities, the full absolute quadratic coefficient
is determined by the three launches (1,0), (0,1), (1,1). -/
theorem quad_action {θ : ℝ} (ht : θ ∈ Ioo 0 π) {U R c D : P → ℝ → ℝ}
    (hu : ∀ t ∈ Icc (-π) π, Lin (fun z => U z t))
    (hr : ∀ t ∈ Icc (-π) π, Lin (fun z => R z t))
    (hc : ∀ t ∈ Icc (-π) π, Quad (fun z => c z t))
    (hd : ∀ t ∈ Icc (-π) π, Quad (fun z => D z t))
    (cu : ∀ z, ContinuousOn (U z) (Icc (-π) π))
    (cr : ∀ z, ContinuousOn (R z) (Icc (-π) π))
    (cc : ∀ z, ContinuousOn (c z) (Icc (-π) π))
    (cd : ∀ z, ContinuousOn (D z) (Icc (-π) π)) :
    Quad (fun z => (∫ t in -π..π, √(cos t-cos θ)*(U z t*R z t/2-(R z t)^2/8)) -
      (∫ t in -θ..θ, (-c z t) * √(cos t - cos θ) + (-D z t) / (2 * √(cos t - cos θ)))) := by
  apply Quad.sub
  · apply quad_integral
    · intro t h
      rw [uIcc_of_le (neg_le_self pi_pos.le)] at h
      exact ((((hu t h).mul (hr t h)).div_const 2).sub ((hr t h).sq.div_const 8)).const_mul _
    · intro z
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (neg_le_self pi_pos.le)]
      exact ContinuousOn.mul (by fun_prop)
        ((((cu z).mul (cr z)).div_const 2).sub (((cr z).pow 2).div_const 8))
  · apply quad_integral
    · intro t h
      rw [uIcc_of_le (neg_le_self ht.1.le)] at h
      have hk := Icc_subset_Icc (neg_le_neg ht.2.le) ht.2.le h
      exact ((hc t hk).neg.mul_const _).add ((hd t hk).neg.div_const _)
    · intro z
      exact Clipped.integrable_action_term ht (cc z).neg (cd z).neg

end PlasmaLean.Circular.Polar
