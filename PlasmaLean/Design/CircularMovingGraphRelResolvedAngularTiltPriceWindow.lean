/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPrices

/-! # An explicit restriction on a quartic approximation -/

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
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


/-- The high-rate time scale for a fourth-power response with a fixed
relative tolerance. Here R is the factor by which the square root of
the guaranteed coefficient grows. -/
def window (J c η R : ℝ) :=
  Real.sqrt (Real.sqrt (J / ((1-η)*c)) / R)

/-- This is a pointwise necessity. Even validity of a one-sided
lower approximation at a single time forces the displayed bound. -/
theorem window_of_le {H J c η R y : ℝ} (p : 0 < c) (n : η < 1)
    (l : 0 < R) (cost : c*R^2 ≤ H) (bound : y ≤ J)
    (model : (1-η)*(H*t^4) ≤ y) : t ≤ window J c η R := by
  have u := sub_pos.mpr n
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ l).mpr
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (mul_pos u p)).mpr
  calc
    _ = (1-η)*(c*R^2*t^4) := by ring
    _ ≤ (1-η)*(H*t^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cost (by positivity)) u.le
    _ ≤ _ := model.trans bound

theorem window_lt {J c η R τ : ℝ} (p : 0 < τ) (l : 0 < R)
    (x : Real.sqrt (J / ((1-η)*c)) / τ^2 < R) :
    window J c η R < τ := by
  apply (Real.sqrt_lt' p).mpr
  rw [div_lt_iff₀ l,mul_comm (τ^2) R]
  exact (div_lt_iff₀ (by positivity : 0 < τ^2)).mp x

theorem window_of_error {H J c η R y : ℝ} (p : 0 < c) (n : η < 1)
    (l : 0 < R) (cost : c*R^2 ≤ H) (bound : y ≤ J)
    (model : |y - H*t^4| ≤ η*(H*t^4)) : t ≤ window J c η R :=
  window_of_le p n l cost bound (by linarith only [(abs_le.mp model).1])

theorem window_zero (J c η : ℝ) :
    Tendsto (window J c η) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x:=Real.sqrt (J / ((1-η)*c)))).div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  unfold window
  simpa only [Real.sqrt_zero] using a.sqrt

/-- The minimum includes the sharper time-dependent field bound.
Both budget constants J and N are fixed before the rates. -/
def duration (J N c η R : ℝ) :=
  min (window J c η R) (Real.sqrt (N / ((1-η)*c)) / R)

theorem duration_of_le {H J N c η R y : ℝ} (p : 0 < c) (n : η < 1)
    (l : 0 < R) (cost : c*R^2 ≤ H) (bound : y ≤ J)
    (rate : y ≤ N*t^2) (pos : 0 < t) (model : (1-η)*(H*t^4) ≤ y) :
    t ≤ duration J N c η R := by
  refine le_min (window_of_le p n l cost bound model) ?_
  have u := sub_pos.mpr n
  apply (le_div_iff₀ l).mpr
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (mul_pos u p)).mpr
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    _ = (1-η)*(c*R^2*t^4) := by ring
    _ ≤ (1-η)*(H*t^4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cost (by positivity)) u.le
    _ ≤ _ := model.trans rate

theorem duration_of_error {H J N c η R y : ℝ} (p : 0 < c) (n : η < 1)
    (l : 0 < R) (cost : c*R^2 ≤ H) (bound : y ≤ J) (rate : y ≤ N*t^2)
    (pos : 0 < t) (model : |y - H*t^4| ≤ η*(H*t^4)) :
    t ≤ duration J N c η R :=
  duration_of_le p n l cost bound rate pos (by linarith only [(abs_le.mp model).1])

theorem duration_zero (J N c η : ℝ) :
    Tendsto (duration J N c η) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x:=Real.sqrt (N / ((1-η)*c)))).div_atTop
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  unfold duration
  simpa only [min_self] using (window_zero J c η).min a

theorem duration_lt {J N c η R τ : ℝ} (p : 0 < τ) (l : 0 < R)
    (x : Real.sqrt (N / ((1-η)*c)) / τ < R) :
    duration J N c η R < τ := by
  apply lt_of_le_of_lt (min_le_right _ _)
  rw [div_lt_iff₀ l,mul_comm τ R]
  exact (div_lt_iff₀ p).mp x

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
