/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularRates

/-! # Pointwise and uniform low-frequency limits of the angular multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {f g : Space → ℝ} {k : Mode} {θ : ℝ} {p : Space}


theorem level_nonneg (k : Mode) : 0 ≤ level k := by
  cases k <;> norm_num [level]

theorem level_bounded (k : Mode) : level k ≤ 6 := by
  cases k <;> norm_num [level]

theorem radial_continuous (k : Mode) : Continuous (radial k) := by
  cases k <;> unfold radial <;> fun_prop

theorem radial_origin (k : Mode) : radial k 0 = level k := by
  cases k <;> norm_num [radial,level]

theorem reduced (k : Mode) {ν γ : ℝ} (n : 0 ≤ ν) (p : 0 < γ)
    (s : Real.sqrt (6*ν*γ) ≤ 1) :
    rate k ν γ = radial k (Real.sqrt (6*ν*γ)) * ν := by
  rw [rate,complement,angularStep,min_eq_right s,Real.sq_sqrt (by positivity)]
  field_simp

theorem rate_bound (k : Mode) {ν γ : ℝ} (n : 0 ≤ ν) (p : 0 < γ) :
    rate k ν γ ≤ level k*ν := by
  have q : (angularStep ν γ)^2 ≤ 6*ν*γ := by
    rw [angularStep]
    exact (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  rw [rate,complement,div_le_iff₀ p]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (radial_bound _ _) q (sq_nonneg _) (level_nonneg _))
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  ring

theorem rate_limit (k : Mode) {ν : ℝ} (n : 0 ≤ ν) :
    Tendsto (rate k ν) (𝓝[>] 0) (𝓝 (level k*ν)) := by
  have z : Tendsto (fun γ => Real.sqrt (6*ν*γ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,id_eq] using
      (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul (6*ν)).sqrt
  have a := ((radial_continuous k).continuousAt.tendsto.comp z).mul_const ν
  rw [radial_origin] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds zero_lt_one)] with γ p q
  exact (reduced k n p q.le).symm

theorem rate_uniform (k : Mode) {A ε : ℝ} (a : 0 ≤ A) (e : 0 < ε) :
    ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ ν ∈ Icc 0 A, |rate k ν γ - level k*ν| < ε := by
  have p : 0 < A+1 := by positivity
  obtain ⟨δ,d,h⟩ := Metric.continuousAt_iff.mp ((radial_continuous k).continuousAt (x:=0))
    (ε/(A+1)) (div_pos e p)
  have z : Tendsto (fun γ => Real.sqrt (6*A*γ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,id_eq] using
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left
        nhdsWithin_le_nhds).const_mul (6*A)).sqrt
  filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds (lt_min d zero_lt_one))]
    with γ g f ν n
  have pg : 0 < γ := g
  have m := (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n.2 (by norm_num : (0:ℝ) ≤ 6))
      pg.le)).trans_lt f
  have j := h (x:=Real.sqrt (6*ν*γ)) (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (lt_min_iff.mp m).1)
  rw [Real.dist_eq,radial_origin] at j
  rw [reduced k n.1 pg (lt_min_iff.mp m).2.le,← sub_mul,abs_mul,abs_of_nonneg n.1]
  exact (mul_le_mul_of_nonneg_left (n.2.trans (le_add_of_nonneg_right zero_le_one))
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ p).mp j)

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
