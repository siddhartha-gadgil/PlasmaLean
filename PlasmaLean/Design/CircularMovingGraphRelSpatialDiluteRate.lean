/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Contract.FinitePulse

/-! # Changing the duration, extensive rates and cumulative totals of a pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute

variable {k T t : ℝ}


/-- Space and time both grow by k. The density falls by k and each
binary source density by k². An integrated rate therefore grows by k. -/
def clock (k : ℝ) (w : PulseRate T) : PulseRate (k*T) where
  rate t := k * w.rate (t/k)
  integrable := by
    have i := w.integrable.comp_mul_left (c:=k⁻¹)
    apply IntervalIntegrable.const_mul
    simpa only [zero_mul,div_inv_eq_mul,mul_comm T k,inv_mul_eq_div] using i

@[simp] theorem clock_total (p : 0 < k) (w : PulseRate T) (t : ℝ) :
    (clock k w).total t = k^2 * w.total (t/k) := by
  unfold PulseRate.total clock
  simp only [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div w.rate p.ne',zero_div,smul_eq_mul,sq,mul_assoc]

theorem clock_time (p : 0 < k) (h : t ∈ Icc 0 (k*T)) : t/k ∈ Icc 0 T :=
  ⟨div_nonneg h.1 p.le,(div_le_iff₀ p).mpr (by rw [mul_comm];exact h.2)⟩

theorem burned (i : PulseSpecies) (k u : ℝ) :
    i.burned (k*u) = k * i.burned u := by
  cases i <;> simp [PulseSpecies.burned,mul_div_assoc]

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
