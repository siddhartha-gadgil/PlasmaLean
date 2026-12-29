/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinRayField

/-! # Grey loss controlled by the mode count on the inner tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Brightness

open Bath.Burn.Rel.Einstein Grey

open Conduction Bath

variable (c : Rel.Control) {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 4 ≤ F z)
    (a : SlowlyVarying ρ Λ F) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)

private theorem scalar {A B r : ℝ} (p : 0 < N) (f : 0 < A) (b : 0 ≤ B)
    (g : A ≤ 1.01 * B) (h : 0.4 ≤ r) :
    N*22 ≤ r*B/N * (56*N^2/A) := by
  have w := mul_le_mul_of_nonneg_right h b
  field_simp
  linarith only [g,w,f]

private theorem ray_track {R t : ℝ} {v z : Space} {m : Medium} {S g : ℝ → ℝ}
    (h : t ∈ Icc (0:ℝ) 10) (r : 0 ≤ R)
    (b : ∀ u ∈ Icc (0:ℝ) 10, ∀ y, m.emission u y = m.rate u y * S u)
    (d : ∀ u ∈ Icc (0:ℝ) 10, HasDerivAt S (g u) u)
    (a : ∀ u ∈ Icc (0:ℝ) 10, |g u| ≤ m.rate u (z - (t-u) • v) * R) :
    |m.intensity (S 0) t z v - S t| ≤ R := by
  let x := z - t • v
  have e : Continuous (fun s : ℝ => (s,x+s • v)) := by fun_prop
  refine Grey.track (a:=fun u => m.rate u (x+u • v)) (j:=fun u => m.emission u (x+u • v))
    (S:=S) (S':=g) (m.ca.comp e) (m.cj.comp e) r (fun u hu => b u hu _) d ?_ h
  intro u hu
  unfold x
  rw [ray_point]
  exact a u hu

include p lo a hz

/-- The intensity error on a ray scales inversely with the local
field square, independent of the maximum field on the device. -/
theorem ray_error (h : t ∈ Icc (0:ℝ) 10) {v : Space} (hv : ‖v‖ ≤ SI.light) :
    |(transfer c N cf).intensity (source c N 0) t z v - source c N t|
      ≤ 56*N^2/F z := by
  have f : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  refine ray_track (m:=transfer c N cf) (S:=source c N) (g:=fun u => N * Einstein.speed c u)
    h (by positivity) (controlled c cf p lo).balance (fun u hu => (temperature_rate c hu).const_mul N) ?_
  intro u hu
  rw [rate c cf N hu,abs_mul,abs_of_pos p]
  apply le_trans (mul_le_mul_of_nonneg_left (temperature_slope c hu) p.le)
  exact scalar p f (le_trans (by norm_num) (lo _)) (a.ray hz h hu hv)
    (response_bounds c hu).1

theorem mean_error (h : t ∈ Icc (0:ℝ) 10) :
    |(transfer c N cf).mean (source c N 0) t z - source c N t| ≤ 56*N^2/F z := by
  have k := norm_integral_le_of_norm_le_const (μ:=isotropic)
    (f:=fun n => (transfer c N cf).intensity (source c N 0) t z (Grey.velocity n) - source c N t)
    (C:=56*N^2/F z) (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs]
      exact ray_error c cf p lo a hz h (velocity_norm n).le)
  rw [integral_sub ((controlled c cf p lo).integrable h z) (integrable_const _)] at k
  simpa [Medium.mean,Real.norm_eq_abs] using k

/-- Cancel the local field square against the tracking error before
estimating the power lost by the electrons. -/
theorem interior_loss (h : t ∈ Icc (0:ℝ) 10) :
    |(transfer c N cf).loss (source c N 0) t z| ≤ 24.08*N := by
  have f : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  have g := controlled c cf p lo
  rw [Medium.loss,g.balance t h,← mul_sub,abs_mul,abs_of_pos (g.positive t h z),abs_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (mean_error c cf p lo a hz h) (g.positive t h z).le)
  rw [rate c cf N h]
  calc
    _ = response c t * (56*N) := by field_simp
    _ ≤ 0.43 * (56*N) := mul_le_mul_of_nonneg_right (response_bounds c h).2 (by positivity)
    _ = 24.08*N := by ring


end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
