/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSnapshotsMotion

/-! # Velocity bounds for smooth local stock measurements -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open GraphMetric.Cuts


variable {A z t t' : ℝ} {ψ : Space → ℝ}

theorem detectorFlux_bound (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (p : Space) (b : SmoothDetector R z h A ψ) (ht : t ∈ Icc (0:ℝ) 10) :
    ‖detectorFlux r p ψ t‖ ≤ A * Transit.cost (R+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ball_control r sg pl ht p (R+1)) b.nonneg)
  rw [← integral_indicator measurableSet_closedBall,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((count_int r t).indicator measurableSet_closedBall).const_mul _)
  filter_upwards with x
  by_cases hx : x ∈ closedBall p (R+1)
  · rw [indicator_of_mem hx]
    have c : ‖motion carrierWeight (r.cells t x)‖ ≤ carriers (r.cells t x) :=
      by
        apply motion_bound
        filter_upwards [r.traces.box t x] with y hy
        exact hy.1
    exact ((fderiv ℝ ψ (x-p)).le_of_opNorm_le (b.slope _) _).trans
      (mul_le_mul_of_nonneg_left c b.nonneg)
  have e : x-p ∉ tsupport ψ := by
    intro v
    apply hx
    rw [mem_closedBall,dist_eq_norm]
    exact mem_closedBall_zero_iff.mp (b.outer v).1
  rw [indicator_of_notMem hx,mul_zero,fderiv_of_notMem_tsupport ℝ e]
  simp

theorem detector_change (sg : Sample.Singular L angle) (pl : 0 < Λ)
    (p : Space) (b : SmoothDetector R z h A ψ) (ht : t ∈ Icc (0:ℝ) 10)
    (ht' : t' ∈ Icc (0:ℝ) 10) :
    |detector r p ψ t - detector r p ψ t'| ≤ A * Transit.cost (R+1) * |t-t'| := by
  have i : IntegrableOn (detectorFlux r p ψ) (Icc (0:ℝ) 10) := by
    refine (integrable_const (A * Transit.cost (R+1))).mono'
      (detectorFlux_meas r p b).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact detectorFlux_bound r sg pl p b hx
  have k {u v : ℝ} (a : u ∈ Icc (0:ℝ) 10) (c : v ∈ Icc (0:ℝ) 10) :
      IntervalIntegrable (detectorFlux r p ψ) volume u v :=
    intervalIntegrable_iff.mpr (i.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc a c)))
  have g := intervalIntegral.integral_add_adjacent_intervals
    (k (show (0:ℝ) ∈ Icc 0 10 by simp) ht') (k ht' ht)
  rw [detector_stocks r sg p b ht,detector_stocks r sg p b ht',← g,← add_assoc,
    add_sub_cancel_left,← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  exact detectorFlux_bound r sg pl p b (uIcc_subset_Icc ht' ht (Ioc_subset_Icc_self hu))

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
