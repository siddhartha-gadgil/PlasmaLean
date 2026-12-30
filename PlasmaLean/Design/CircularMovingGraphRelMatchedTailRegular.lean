/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedColdCurrent

/-! # Derivative bounds from the spatial tail inequality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {a s : E → ℝ}

/-- Only local bounds are needed for smooth extension at a fixed
device size. Constants here need not be uniform as the size grows. -/
structure TailRegular (Ω : Set E) (a s : E → ℝ) : Prop where
  mass : ∀ x ∉ Ω, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ y in 𝓝[Ω] x,
    s y ∈ Ioc (0:ℝ) 1 ∧ infDist y Ωᶜ ≤ B*s y ∧ A * (s y)^6 * tail (s y) ≤ a y
  derivatives : ∀ w : List E, ∀ x ∉ Ω, ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ y in 𝓝[Ω] x, ‖chain a w y‖ * s y ^ n ≤ C * tail (s y)

theorem ratio_bound {t r d A B C F : ℝ} {n : ℕ}
    (a : 0 < A) (b : 0 < B) (c : 0 < C) (f : 0 ≤ F)
    (j : 0 < r) (p : 0 ≤ d) (m : d ≤ B*r)
    (l : A * r^6 * tail r ≤ t) (u : F * r^n ≤ C * tail r) :
    F / t * d ^ (n+6) ≤ B ^ (n+6) * C / A := by
  have pt := lt_of_lt_of_le (mul_pos (mul_pos a (pow_pos j 6)) (tail_pos r)) l
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p m (n+6)) (by positivity :
    0 ≤ F / t)).trans
  rw [div_mul_eq_mul_div, div_le_div_iff₀ pt a]
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity :
    0 ≤ B ^ (n+6) * C))
  rw [mul_pow,pow_add r]
  convert mul_le_mul_of_nonneg_right u (show 0 ≤ A*B^(n+6)*r^6 by positivity) using 1 <;> ring

theorem TailRegular.relative (h : TailRegular Ω a s) : Relative Ω a := by
  intro w x hx
  obtain ⟨A,B,u,v,i⟩ := h.mass x hx
  obtain ⟨n,C,r,j⟩ := h.derivatives w x hx
  refine ⟨n+6,B^(n+6)*C/A,by positivity,?_⟩
  filter_upwards [i,j] with y hy gy
  obtain ⟨k,b,c⟩ := hy
  have pt := lt_of_lt_of_le (mul_pos (mul_pos u (pow_pos k.1 6)) (tail_pos _)) c
  rw [norm_div,Real.norm_eq_abs (a y),abs_of_pos pt]
  exact ratio_bound u v r (norm_nonneg _) k.1 infDist_nonneg b c gy

theorem TailRegular.log (h : TailRegular Ω a s) (m : ∀ x ∈ Ω, a x ∈ Ioc (0:ℝ) 1) :
    Growth Ω (fun x => Real.log (a x)) := by
  intro x hx
  obtain ⟨A,B,u,v,i⟩ := h.mass x hx
  refine ⟨1,B*(|Real.log A|+7),by positivity,?_⟩
  filter_upwards [i,self_mem_nhdsWithin] with y hy e
  obtain ⟨k,b,c⟩ := hy
  rw [pow_one]
  apply (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tail_log k (m y e) u c) v.le

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
