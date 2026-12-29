/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseResidual

/-! # Pointwise and angular estimates on the inverse-frequency branch -/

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
namespace Tint

open Bath

variable (c : Rel.Control) {F : Space → ℝ} {N ρ Λ t : ℝ}
    (cf : Continuous F) (p : 0 < N) (lo : ∀ z, 2 ≤ F z)
open Conduction

variable (a : Nearby N ρ Λ F) {z : Space} (hz : z ∈ axisTube (ρ/2) Λ)
    (w : N*F z ≤ 0.04)

include p lo a hz w


theorem ray_error (h : t ∈ Icc (0:ℝ) 10) {v : Space} (hv : ‖v‖ ≤ SI.light) :
    |ray (transfer c N cf) (seed c N F) t z v - source c N F t z| ≤ 41*N^2 := by
  have u : N ≤ 0.04 := (le_mul_of_one_le_right p.le
    (le_trans (by norm_num) (lo z))).trans w
  refine Tint.track (S:=fun s => source c N F s z) (dS:=fun s => N*F z*Hue.derivative c s)
    h ?_ (fun s hs => (Hue.differentiate c hs).const_mul _) ?_
  · have i : (0:ℝ) ∈ Icc 0 10 := by norm_num
    have b := a.ray hz h i hv
    rw [sub_zero] at b
    exact (mismatch c p i b).trans (by linarith only [sq_nonneg N])
  exact fun s hs => residual c cf p lo u hs (a.ray hz h hs hv)

theorem ray_bounds (h : t ∈ Icc (0:ℝ) 10) {v : Space} (hv : ‖v‖ ≤ SI.light) :
    ray (transfer c N cf) (seed c N F) t z v ∈ Ioo (0:ℝ) 0.91 := by
  have u : N ≤ 0.04 := (le_mul_of_one_le_right p.le
    (le_trans (by norm_num) (lo z))).trans w
  have e := abs_le.mp (ray_error c cf p lo a hz w h hv)
  have y := source_bounds c p lo h z
  constructor
  · linarith only [y.1,e.1,p,mul_le_mul_of_nonneg_left u p.le]
  linarith only [y.2,e.2,w,pow_le_pow_left₀ p.le u 2]

theorem angular_bound (t : ℝ) (h : t ∈ Icc (0:ℝ) 10) (n : Direction) :
    ‖ray (transfer c N cf) (seed c N F) t z (Grey.velocity n)‖ ≤ 0.91 := by
  have b := ray_bounds c cf p lo a hz w h (velocity_norm n).le
  exact (Real.norm_of_nonneg b.1.le).trans_le b.2.le

theorem mean_error (h : t ∈ Icc (0:ℝ) 10) :
    |mean (transfer c N cf) (seed c N F) t z - source c N F t z| ≤ 41*N^2 := by
  have k := norm_integral_le_of_norm_le_const (μ:=isotropic)
    (f:=fun n => ray (transfer c N cf) (seed c N F) t z (Grey.velocity n) - source c N F t z)
    (C:=41*N^2) (ae_of_all _ fun n => by
      rw [Real.norm_eq_abs]
      exact ray_error c cf p lo a hz w h (velocity_norm n).le)
  rw [integral_sub (integrable _ _ (seed_continuous c cf N) (angular_bound c cf p lo a hz w) h)
    (integrable_const _)] at k
  simpa [mean,Real.norm_eq_abs] using k

theorem interior_loss (h : t ∈ Icc (0:ℝ) 10) :
    |loss (transfer c N cf) (seed c N F) t z| ≤ 19.68 * (N*F z) := by
  rw [loss,balance c cf p h z,← mul_sub,abs_mul,abs_of_pos (positive c cf p lo h z),
    abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (mean_error c cf p lo a hz w h)
    (positive c cf p lo h z).le) ?_
  rw [rate c cf N h]
  have r : 0 < F z := lt_of_lt_of_le (by norm_num) (lo z)
  field_simp
  linarith only [(Hue.rate_bounds c h).2]


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
