/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTen
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseForce

/-! # Charged momentum tests on the common velocity stop -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}

theorem test_bound (i : Fin 6) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1)
    {d : ℝ} {p : Species.Momentum} (h : p ∈ allSlots d) :
    ‖place i (stressTest (masses i) X Y) p‖ ≤ |d| := by
  rw [place]
  split
  · have u : ‖p.2‖ ≤ |d| := (mem_closedBall_zero_iff.mp h.2).trans (le_abs_self _)
    have k := (shell_bounds (masses_pos i) p.2).2
    rw [stressTest,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      (abs_nonneg _) (by positivity)).trans
      ((mul_le_mul (mul_le_mul hx u (norm_nonneg _) zero_le_one)
        (mul_le_mul hy k (norm_nonneg _) zero_le_one) (by positivity) (by positivity)).trans_eq
          (by ring))
  rw [norm_zero]
  exact abs_nonneg _

theorem component_difference {U V : Cell} (hu : Discrepancy.Exterior.confined L U) (hv : Discrepancy.Exterior.confined L V)
    (i : Fin 6) {X Y : Space} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖MeteredRun.component i U X Y - MeteredRun.component i V X Y‖ ≤ |L| * ‖U-V‖ := by
  let φ := place i (stressTest (masses i) X Y)
  have c : Continuous φ := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    by_cases k : j = i
    · simpa only [φ,place,k,ite_true] using stressTest_cont (masses_pos i) X Y
    simp only [φ,place,ite_eq_right k]
    exact continuous_const
  have m : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have lip : LipschitzWith ⟨|L|,abs_nonneg L⟩ (integralTest (crop L φ)) := by
    apply integralTest_lip (c.measurable.indicator m)
    intro p
    by_cases h : p ∈ allSlots L
    · rw [indicator_of_mem h]
      exact test_bound i hx hy h
    rw [indicator_of_notMem h,norm_zero]
    exact abs_nonneg _
  have a (Z : Cell) (hz : Discrepancy.Exterior.confined L Z) :
      MeteredRun.component i Z X Y = integralTest (crop L φ) Z := by
    apply integral_congr_ae
    filter_upwards [hz] with p hp
    by_cases j : p ∈ allSlots L
    · rw [crop,indicator_of_mem j]
    have k : p.2 ∉ closedBall (0:Space) L := fun h => j ⟨trivial,h⟩
    rw [hp k,zero_mul,zero_mul]
  rw [a U hu,a V hv]
  have u := lip.dist_le_mul U V
  rw [dist_eq_norm,dist_eq_norm] at u
  exact u

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
