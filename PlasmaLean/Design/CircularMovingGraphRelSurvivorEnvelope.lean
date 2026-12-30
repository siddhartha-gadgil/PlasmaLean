/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorReciprocal

/-! # The sharp instantaneous envelope follows from survivor selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

theorem increasing {r x y : ℝ} (p : 0 ≤ r) (a : r ≤ 0.05)
    (b : 0 < x) (c : x < y) (z : y ≤ 2.607) :
    x/(1+r*x)^2 < y/(1+r*y)^2 := by
  have yp := b.trans c
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have n : 0 < 1-r^2*x*y := by
    have i : r^2 ≤ 0.05^2 := pow_le_pow_left₀ p a 2
    have e := mul_le_mul (mul_le_mul i (c.le.trans z) b.le (by positivity)) z
      yp.le (by positivity)
    linarith only [e]
  linarith only [mul_pos (sub_pos.mpr c) n]

include d

theorem selected_envelope (h : t ∈ Icc 0 S) (y : ℝ) (c : mean μ ν k u v t < y) (b : y ≤ 2.607) :
    eventRate μ ν q k u v t < q*y/(4*(1+q*t/2*y)^2) := by
  let x := mean μ ν k u v t
  have p : 0 < q := by linarith [d.scale.1]
  have z : 0 ≤ q*t/2 := div_nonneg (mul_nonneg p.le h.1) (by norm_num)
  have l : q*t/2 ≤ 0.05 := by
    linarith only [mul_le_mul d.scale.2 (h.2.trans d.duration.2) h.1 (by norm_num)]
  have a : eventRate μ ν q k u v t = q/4 * (x*mass μ u t ^ 2) :=
    congrArg (q/4 * ·) (div_mul_cancel₀ _ (pow_ne_zero 2 (mass_pos d h).ne')).symm
  have r : 0 < y := (mean_pos d h).trans c
  have l₀ : 0 < 1+q*t/2*y := by positivity
  rw [a,show q*y/(4*(1+q*t/2*y)^2) = q/4 * (y/(1+q*t/2*y)^2) by field_simp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  refine lt_of_le_of_lt ?_ (increasing z l (mean_pos d h) c b)
  rw [div_eq_mul_inv,← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_pos d h).le (frozen_window d h).2 2)
    (mean_pos d h).le

theorem envelope (h : t ∈ Icc 0 S) (y : ℝ) (c : (∫ z, k z ∂μ.prod ν) < y) (b : y ≤ 2.607) :
    eventRate μ ν q k u v t < q*y/(4*(1+q*t/2*y)^2) := by
  exact selected_envelope d h y ((mean_ceiling d h).trans_lt c) b

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
