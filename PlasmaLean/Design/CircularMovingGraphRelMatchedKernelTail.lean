/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelDerivative

/-! # Tail comparison on the inward cap of a smoothing ball -/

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

def offset (s : ℝ) := s - 3*s^2/16

theorem offset_range (h : s ∈ Ioc (0:ℝ) 1) : offset s ∈ Ioc (0:ℝ) 1 ∧
    s/2 ≤ offset s ∧ offset s ≤ s := by
  unfold offset
  have a : s/2 ≤ s-3*s^2/16 := by nlinarith [h.1,h.2]
  have b : s-3*s^2/16 ≤ s := by nlinarith
  exact ⟨⟨(half_pos h.1).trans_le a,b.trans h.2⟩,a,b⟩

theorem depth_pos (h : s ∈ Ioc (0:ℝ) 1) : 0 < s*(2-s) :=
  mul_pos h.1 (by linarith [h.2])

theorem offset_tail (h : s ∈ Ioc (0:ℝ) 1) :
    Real.exp (-1) * tail s ≤ tail (offset s) := by
  obtain ⟨a,b,c⟩ := offset_range h
  have d : s ≤ s*(2-s) := by nlinarith [h.1,h.2]
  have e : s/2 ≤ offset s*(2-offset s) := by nlinarith [a.1,a.2]
  have f : s*(2-s) - offset s*(2-offset s) ≤ s^2/2 := by
    have g : s - offset s = 3*s^2/16 := by unfold offset; ring
    nlinarith [sq_le_sq₀ a.1.le h.1.le |>.mpr c]
  have j := mul_le_mul d e (half_pos h.1).le (depth_pos h).le
  have v : (offset s*(2-offset s))⁻¹ ≤ 1 + (s*(2-s))⁻¹ := by
    have k := depth_pos h
    have l := depth_pos a
    rw [inv_le_iff_one_le_mul₀ l,mul_comm (1+_),mul_add,mul_one,← div_eq_mul_inv,
      ← sub_le_iff_le_add',le_div_iff₀ k]
    nlinarith only [f,j]
  rw [tail,tail,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem exponent (h : s ∈ Ioc (0:ℝ) 1) : expNegInvGlue (s*(2-s)) = tail s := by
  rw [expNegInvGlue,ite_eq_right (depth_pos h).not_ge]
  rfl

theorem density_upper (p : 0 < r) (h : s ∈ Ioc (0:ℝ) 1) (e : r*(1-s) ≤ ‖x‖) :
    density r x ≤ factor/r^3 * tail s := by
  rw [← exponent h]
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (height_le p h.2 e))
    (div_nonneg factor_pos.le (by positivity))

theorem density_lower (p : 0 < r) (h : s ∈ Ioc (0:ℝ) 1) (e : ‖x‖ ≤ r*(1-s)) :
    factor/r^3 * tail s ≤ density r x := by
  have v : ‖x‖ / r ≤ 1-s := (div_le_iff₀ p).mpr (by rwa [mul_comm])
  have u : s*(2-s) ≤ height r x := by
    unfold height
    nlinarith [pow_le_pow_left₀ (div_nonneg (norm_nonneg _) p.le) v 2]
  rw [← exponent h]
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone u)
    (div_nonneg factor_pos.le (by positivity))

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
