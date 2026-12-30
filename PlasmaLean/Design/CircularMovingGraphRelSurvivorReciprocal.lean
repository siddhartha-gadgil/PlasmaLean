/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorSelection

/-! # Comparison of the surviving fraction with frozen-reactivity histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection

open MeasureTheory Set Filter Topology
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    (d : Depletion μ ν q S k u v)

include d

theorem inverse_deriv (h : t ∈ Ioo 0 S) :
    HasDerivAt (fun s => (mass μ u s)⁻¹) (q/2 * mean μ ν k u v t) t := by
  have p := mass_pos d (Ioo_subset_Icc_self h)
  convert (mass_deriv d h).inv p.ne' using 1
  unfold mean
  field_simp

theorem inverse_window (h : t ∈ Icc 0 S) :
    1 + q*t/2 * mean μ ν k u v t ≤ (mass μ u t)⁻¹ ∧
    (mass μ u t)⁻¹ ≤ 1 + q*t/2 * mean μ ν k u v 0 := by
  rcases h.1.eq_or_lt with e|pt
  · simp [← e,mass_zero d]
  have p : 0 < q := by linarith [d.scale.1]
  have c : ContinuousOn (fun s => (mass μ u s)⁻¹) (Icc 0 t) :=
    ((mass_continuous d).inv₀ (fun _ j => (mass_pos d j).ne')).mono (Icc_subset_Icc_right h.2)
  obtain ⟨s,j,z⟩ := exists_hasDerivAt_eq_slope _ (fun s => q/2 * mean μ ν k u v s)
    pt c (fun _ i => inverse_deriv d ⟨i.1,i.2.trans_le h.2⟩)
  have e := (eq_div_iff (sub_pos.mpr pt).ne').mp z
  rw [mass_zero d,inv_one] at e
  have i : s ∈ Icc 0 S := ⟨j.1.le,j.2.le.trans h.2⟩
  have l := mean_antitone d i h j.2.le
  have r := mean_antitone d (left_mem_Icc.mpr d.duration.1) i j.1.le
  constructor
  · linarith only [e,mul_le_mul_of_nonneg_left l (mul_pos p pt).le]
  · linarith only [e,mul_le_mul_of_nonneg_left r (mul_pos p pt).le]

theorem frozen_window (h : t ∈ Icc 0 S) :
    (1 + q*t/2 * mean μ ν k u v 0)⁻¹ ≤ mass μ u t ∧
    mass μ u t ≤ (1 + q*t/2 * mean μ ν k u v t)⁻¹ := by
  have a := inverse_window d h
  have m := mass_pos d h
  have x := mean_pos d (left_mem_Icc.mpr d.duration.1)
  have y := mean_pos d h
  have b : 0 ≤ q*t/2 := div_nonneg (mul_nonneg (by linarith [d.scale.1]) h.1) (by norm_num)
  exact ⟨(inv_le_comm₀ (by positivity) m).mpr a.2,(le_inv_comm₀ m (by positivity)).mpr a.1⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Selection
