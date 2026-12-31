/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularBilinear

/-! # One-sided derivative of the edge cooling law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species Kernel
variable {l : ℝ}



theorem inverse_zero : Tendsto (fun s : ℝ => (1 - 1 / 30 * Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 1 - 1 / 30 * Real.log s) (𝓝[>] 0) atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (30 * (1-b)))]
      with s p
    linarith only [p]
  exact h.inv_tendsto_atTop

theorem scale_zero : Tendsto cold (𝓝[>] 0) (𝓝 0) := by
  apply (show Tendsto (fun s : ℝ => (1 - 1 / 30 * Real.log s)⁻¹ ^ 6) (𝓝[>] 0) (𝓝 0)
    from by simpa using inverse_zero.pow 6).congr'
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with s h
  exact (cold_low h.2).symm

theorem scale_derivative {s : ℝ} (h : s ∈ Ioo (0:ℝ) (1/4)) :
    HasDerivAt cold (1 / 5 * (1 - 1 / 30 * Real.log s)⁻¹^7 / s) s := by
  have p : 0 < 1 - 1 / 30 * Real.log s := sub_pos.mpr
    (by linarith only [Real.log_nonpos h.1.le (h.2.le.trans (by norm_num))])
  have d := ((((Real.hasDerivAt_log h.1.ne').const_mul (1 / 30)).const_sub 1).inv p.ne').pow 6
  have e : cold =ᶠ[𝓝 s] (fun y => 1 - 1 / 30 * Real.log y)⁻¹ ^ 6 := by
    filter_upwards [Iio_mem_nhds h.2] with y r
    exact cold_low (le_of_lt r)
  convert d.congr_of_eventuallyEq e using 1
  simp only [Pi.inv_apply,Nat.cast_ofNat,neg_neg]
  norm_num
  field_simp
  norm_num

theorem scaled_derivative_zero :
    Tendsto (fun s : ℝ => s * deriv cold s) (𝓝[>] 0) (𝓝 0) := by
  apply (show Tendsto (fun s : ℝ => 1 / 5 * (1 - 1 / 30 * Real.log s)⁻¹ ^ 7) (𝓝[>] 0) (𝓝 0)
    from by simpa using (inverse_zero.pow 7).const_mul ((5:ℝ)⁻¹)).congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with s h
  rw [(scale_derivative h).deriv,mul_div_cancel₀ _ h.1.ne']

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
