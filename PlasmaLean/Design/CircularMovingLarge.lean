/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingScale

/-! # Choosing a comparison radius for fixed pressure ratios -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped ContDiff Interval NNReal

theorem moving_large {μ P Q H C r ε : ℝ} (pm : 0 < μ) (pq : Q < P) (qh : H < Q)
    (pr : 0 < r) (pe : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u t a b : ℝ, 0 < u → L^2*u^3 = μ*(P-Q) →
      L^2*t = μ*(P-H) → u^2/2 < |a-b| → |a-b| < 3*u^2 →
      let D := √(t-u^3)
      0 < D ∧ D < ε ∧ D ≤ 1 ∧ |t-u^3| ≤ D^2 ∧ 2*u^2+|a-b| ≤ D ∧
      C*D < r ∧ 2*C*D^2 < r*|a-b| := by
  let k := (Q-H)/(P-Q)
  have pk : 0 < k := div_pos (sub_pos.mpr qh) (sub_pos.mpr pq)
  have h : Continuous (fun u : ℝ => √(k*u^3)) := by fun_prop
  have ev : ∀ᶠ u : ℝ in 𝓝 0, √(k*u^3) < ε :=
    h.continuousAt.eventually (gt_mem_nhds (by simp [pe]))
  obtain ⟨d,pd,bd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((moving_radius (C := C) pk pr).and (ev.filter_mono nhdsWithin_le_nhds))
  obtain ⟨z,pz,sub⟩ := Metric.mem_nhds_iff.mp pd
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_gt_atTop (μ*(P-Q)/z^3)]
    with L pl big
  intro u t a b pu eq et lo hi
  have pL : 0 < L := by linarith
  have uz : u < z := by
    by_contra! le
    have le' := pow_le_pow_left₀ pz.le le 3
    have ls : L ≤ L^2 := by nlinarith
    have gt := (div_lt_iff₀ (by positivity : 0 < z^3)).mp big
    linarith [mul_le_mul ls le' (by positivity) (by positivity)]
  have mem : u ∈ d := sub (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos pu]; exact uz)
  have e := bd (show u ∈ d ∩ Ioi 0 from ⟨mem,pu⟩)
  have rel : t-u^3 = k*u^3 := by
    apply mul_left_cancel₀ (show L^2 ≠ 0 by positivity)
    rw [mul_sub,et,eq,mul_left_comm,eq]
    unfold k
    have pp := sub_pos.mpr pq
    field_simp
    ring
  rw [rel]
  have res := e.1 a b lo hi
  exact ⟨res.1,e.2,res.2⟩

end PlasmaLean.Circular.CoilControl.Newton
