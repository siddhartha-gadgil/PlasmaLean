/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # The quadratic coefficient of the critical period -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Real

theorem critical_limit {f m : ℝ → ℝ} {C a b c d : ℝ} (pc : 0 < C)
    (eq : ∀ t, m t = 4*π+t*a+t^2*b+t^3*c+t^4*d)
    (approx : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < m t ∧ |f t / m t - 1| ≤ C*t^5) :
    Tendsto (fun t => (4*π+a*t-f t)/t^2) (𝓝[>] 0) (𝓝 (-b)) := by
  have cm : Continuous m := by rw [funext eq]; fun_prop
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hi : Tendsto (fun t => C*t^3*m t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((t0.pow 3).const_mul C).mul (cm.continuousAt.tendsto.comp t0)
  have he : Tendsto (fun t => (m t-f t)/t^2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hi
    filter_upwards [approx,self_mem_nhdsWithin] with t h ht
    have pt : 0 < t := ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos pt),div_le_iff₀ (sq_pos_of_pos pt)]
    have e : |m t - f t| = |f t / m t - 1| * m t := by
      have k := abs_mul (f t / m t - 1) (m t)
      rw [sub_mul,div_mul_cancel₀ _ h.1.ne',one_mul,abs_of_pos h.1,abs_sub_comm] at k
      exact k
    rw [e]
    exact (mul_le_mul h.2 le_rfl h.1.le (by positivity)).trans_eq (by ring)
  have lim : Tendsto (fun t => (m t-f t)/t^2 - b - t*c - t^2*d) (𝓝[>] 0) (𝓝 (-b)) := by
    simpa using ((he.sub_const b).sub (t0.mul_const c)).sub ((t0.pow 2).mul_const d)
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pt : 0 < t := ht
  rw [eq]
  field_simp
  ring

end PlasmaLean.Circular.Construction.Flow
