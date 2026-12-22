/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSampleBounds

/-! # Uniform control of the pressure functions off the central graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

open Setup

theorem pencil_twist {a b z j : ℂ} {u E : ℝ} (hu : 0 < u)
    (hb : ‖b/j^2-a/j^2‖ ≤ u*E) (hz : z ∈ ball (0:ℂ) 4) :
    ‖pencil u a b a z / j^2 - a/j^2‖ ≤ 81*E := by
  have eq : pencil u a b a z / j^2 = pencil u (a/j^2) (b/j^2) (a/j^2) z := by
    simp only [pencil,div_eq_mul_inv]
    ring
  have h := pencil_affine (a := a/j^2) (b := b/j^2) (c := a/j^2) (x := a/j^2)
    (y := 0) (z := z) hu
  simp only [mul_zero,add_zero,sub_zero,sub_self] at h
  have p : 0 ≤ E := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hb) hu
  rw [eq,h]
  exact pencil_bound hu (by simpa using p) (by simpa using hb) (by simpa using p) hz

variable {t m M β N μ r C D A B J Q x y L : ℝ} {q : Plan} {S T : MetricSheet t m M β}

theorem SampleBounds.twist (b : SampleBounds N μ r C) (d : S.Comparison T q x y D A B J Q)
    {z : Angles} {v : State5} {u : ℂ}
    (h : S.SampleAt N μ (v.1,z.2)) (k : T.SampleAt N μ (v.1,z.2))
    (hp : ‖momentum v‖ ≤ r) (hj : ‖v.2.2.1-1‖ ≤ r) (hz : u ∈ ball (0:ℂ) 4)
    (le : ‖T.sample (v.1,z.2) 0 1 - S.sample (v.1,z.2) 0 1‖ ≤ (x-y)*L) :
    ‖d.pair.setup.twist u z v - S.bend z (position v)/v.2.2.1^2‖ ≤ 81*(C*L*D) ∧
    ‖d.pair.setup.twist u z v‖ ≤ C + 81*(C*L*D) := by
  have a := b.control (z := z) (w := position v) h hp hj
  have a₀ := b.control (z := z) (w := (v.1,0)) h (by simpa using b.pr.le) hj
  have a' := b.control (z := z) (w := position v) k hp hj
  have e := (b.compare (z := z) (w := position v) h k hp hj le).2.2
  have step : C*((x-y)*L) = (x-y)/D*(C*L*D) := by
    have := d.pd
    field_simp
  rw [step] at e
  have p := pencil_twist (div_pos (sub_pos.mpr d.lt) d.pd) e hz
  rw [d.twist_eq u a.1 a'.1 a₀.1]
  refine ⟨p,?_⟩
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm C]; exact add_le_add p a.2.2.2)

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
