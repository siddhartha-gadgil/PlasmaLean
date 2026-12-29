/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteLimits
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteTransport

/-! # The same finite-pulse goal at lower density and longer duration -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

namespace Dilute


theorem met {A B : Prop} {Q : PulseGoal} {f s c n m : ℝ} (p : 1 ≤ m)
    (a : Q.Met A f s c n) (b : B) :
    Q.Met B (m*f) (m*s) (m*c) (m*n) := by
  have h : 0 < m := zero_lt_one.trans_le p
  cases Q with
  | maintain => exact ⟨b,trivial⟩
  | yield q pq =>
    exact ⟨b,(le_mul_of_one_le_left pq.le p).trans (mul_le_mul_of_nonneg_left a.2 h.le)⟩
  | absorbedGain q _ =>
    obtain ⟨_,u,v,w,l⟩ := a
    refine ⟨b,mul_nonneg h.le u,mul_nonneg h.le v,?_,?_⟩
    · rw [← mul_add]
      exact mul_pos h w
    rw [← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left l h.le
  | netElectric q pq =>
    exact ⟨b,(le_mul_of_one_le_left pq.le p).trans (mul_le_mul_of_nonneg_left a.2 h.le)⟩

/-- The schedule, pulse duration, density floor and power ceilings are
rescaled before seeing the history. The dimensionless absorbed gain
target is unchanged. -/
theorem performance {k : ℝ} (p : 0 < k) (pk : 1 ≤ k) {s : PulseSpec}
    {h : PulseHistory s.duration} (u : FinitePulsePerformance s h) :
    FinitePulsePerformance (target p s) (history k h) := by
  obtain ⟨i,j⟩ := u.maintained
  have a := met (one_le_pow₀ pk (n:=2)) u
    (And.intro (transport p i) (limits p pk j))
  change s.goal.Met _ ((clock k h.fusion).total (k*s.duration))
    ((k.toNNReal^2*h.startupAbsorbed : ℝ≥0) : ℝ)
    ((clock k (h.volume 1).aux).total (k*s.duration))
    (((k.toNNReal^2*h.grossCycleElectric : ℝ≥0) : ℝ) -
      ((k.toNNReal^2*h.drawnCycleElectric : ℝ≥0) : ℝ))
  rw [clock_total p,clock_total p,mul_div_cancel_left₀ _ p.ne']
  simp only [NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ p.le,← mul_sub]
  exact a

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
