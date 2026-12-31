/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContinuation

/-! # Uniform spectral collapse at the cold vacuum edge -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Edge
variable {s : ℝ}

/-- A vanishing bound at the edge, including the exact zero-density
point where the convention for the momentum scale is discontinuous. -/
theorem cold_square (h : s ∈ Icc (0:ℝ) 1) :
    (s / cold s ^ 5)^2 ≤ s * (Real.exp 1 * (Nat.factorial 60 : ℝ)) := by
  rcases h.1.eq_or_lt with e|p
  · simp [← e]
  have r := slow_range h
  have a := Real.pow_div_factorial_le_exp (1 - Real.log s)
    ((zero_le_one.trans r.1).trans r.2) 60
  rw [Real.exp_sub,Real.exp_log p] at a
  have t := (div_le_div_iff₀ (by positivity) p).mp a
  have q := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans r.1) r.2 60) p.le).trans t
  calc
    _ = s * (slow s ^ 60 * s) := by
      rw [cold,← pow_mul, inv_pow,div_inv_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q p.le

theorem cold_limit {s : ℕ → ℝ} (unit : ∀ n, s n ∈ Icc (0:ℝ) 1)
    (thin : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => s n / cold (s n) ^ 5) atTop (𝓝 0) := by
  have h := (thin.mul_const (Real.exp 1 * (Nat.factorial 60 : ℝ))).sqrt
  rw [zero_mul,Real.sqrt_zero] at h
  exact squeeze_zero
    (fun n => div_nonneg (unit n).1 (pow_nonneg (cold_range (unit n)).1.le _))
    (fun n => Real.le_sqrt_of_sq_le (cold_square (unit n))) h

theorem cold_cont {s : ℕ → ℝ} {t : ℝ} (pos : 0 < t)
    (lim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => cold (s n)) atTop (𝓝 (cold t)) := by
  have c := (smooth_switch.continuous.tendsto t).comp lim
  have j := (Real.continuousAt_log pos.ne').tendsto.comp lim
  have p : 1 - (1 / 30 * switch t) * Real.log t ≠ 0 := by
    rcases le_total t 1 with g|g
    · exact (zero_lt_one.trans_le (slow_range ⟨pos.le,g⟩).1).ne'
    simp [switch,Real.smoothTransition.one_of_one_le (show 1 ≤ 4*t-1 by linarith)]
  exact ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul c).mul j)).inv₀ p).pow 6

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
