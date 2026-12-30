/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernel

/-! # All mollified mass derivatives are exponentially bounded in the tail -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}

theorem height_le (p : 0 < r) (m : s ≤ 1) (e : r * (1-s) ≤ ‖x‖) :
    height r x ≤ s * (2-s) := by
  have l : 1-s ≤ ‖x‖ / r := (le_div_iff₀ p).mpr (by rwa [mul_comm])
  unfold height
  nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr m) l 2]

theorem derivative_estimate (p : 0 < r) (w : List Space) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : Space), ∀ s ∈ Ioc (0:ℝ) 1, r * (1-s) ≤ ‖x‖ →
      ‖chain (density r) w x‖ * s^n ≤ C * tail s := by
  have t := (weighted_density r).words (smooth_height r) w
  obtain ⟨n,C,b,h⟩ := t.estimate (isCompact_closedBall 0 r)
  refine ⟨n,C,b,?_⟩
  intro x s hs e
  rcases le_total ‖x‖ r with a|a
  · exact h x (mem_closedBall_zero_iff.mpr a) s hs (height_le p hs.2 e)
  rw [t.zero ((height_nonpos p).mpr a),norm_zero,zero_mul]
  exact mul_nonneg b.le (tail_pos _).le

def mass (r : ℝ) (μ : Measure Space) : Space → ℝ := average μ (density r)

variable [IsFiniteMeasure μ]

theorem smooth_mass (p : 0 < r) : ContDiff ℝ ∞ (mass r μ) :=
  smooth_average (smooth _) (compact p)

theorem derivatives (p : 0 < r) (w : List Space) :
    ∃ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (x : Space), ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ᵐ y ∂μ, r * (1-s) ≤ ‖x-y‖) → ‖chain (mass r μ) w x‖ * s^n ≤ C * tail s := by
  obtain ⟨n,C,b,h⟩ := derivative_estimate p w
  have u : 0 ≤ μ.real univ := measureReal_nonneg
  refine ⟨n,(μ.real univ+1)*C,by positivity,?_⟩
  intro x s hs e
  have d := integrable_shift (μ:=μ) (smooth_chain (smooth r) w).continuous
    (compact_chain (compact p) w) x
  rw [mass,chain_average (smooth r) (compact p),average]
  apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hs.1.le n)).trans
  rw [← integral_mul_const]
  apply (integral_mono_ae (d.norm.mul_const _) (integrable_const (C*tail s))
    (e.mono fun y hy => h _ s hs hy)).trans
  rw [integral_const,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg b.le (tail_pos _).le)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
