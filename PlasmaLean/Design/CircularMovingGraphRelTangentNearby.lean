/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentAngle

/-! # Short secants in an azimuth-preserving chart -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


private theorem ordinate {y : Space} {u : ℝ}
    (e : transverse 0 y ^ 2 = r2 y * sin (u-0) ^ 2) :
    |y 1| = √(r2 y) * |sin u| := by
  simp only [transverse,cos_zero,sin_zero,mul_one,mul_zero,sub_zero] at e
  rw [← Real.sqrt_sq_eq_abs,e,Real.sqrt_mul (show 0 ≤ r2 y by unfold r2; positivity),
    Real.sqrt_sq_eq_abs]

theorem nearby {V : Set Space} (s : PolarCover κ V) (p : 0 < ρ) (m : x ∈ V)
    (zero : x 1 = 0) (floor : ρ < √(r2 x))
    {U : Set Space} (nb : U ∈ 𝓝 x) :
    ∃ (y : Space) (h : ℝ), y ∈ V ∧ y ∈ U ∧ 0 < h ∧
      ‖y-x‖ ≤ (κ:ℝ)*h ∧ ρ*h ≤ 2*|(y-x) 1| := by
  obtain ⟨F,l,e,a⟩ := s
  rw [e] at m
  obtain ⟨q,hq,rfl⟩ := m
  have j := ordinate (a q hq 0)
  rw [zero,abs_zero,eq_comm,mul_eq_zero] at j
  have sn := abs_eq_zero.mp (j.resolve_left (p.trans floor).ne')
  have cr : Continuous (fun y : Space => √(r2 y)) :=
    (continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_r2 y).continuousAt).sqrt
  obtain ⟨ε,pe,small⟩ := Metric.mem_nhds_iff.mp (inter_mem nb (cr.continuousAt.eventually
    (lt_mem_nhds floor)))
  obtain ⟨h,ph,lh⟩ := exists_between (lt_min pi_div_two_pos (div_pos pe (by positivity :
    0 < (κ:ℝ) + 1)))
  obtain ⟨r,i,b,k⟩ := step_angle hq sn ph (lh.trans_le (min_le_left ..)).le
  have w := l.dist_le_mul _ i _ hq
  rw [b] at w
  have v : F r ∈ ball (F q) ε := by
    rw [mem_ball]
    exact w.trans_lt (by linarith [(lt_div_iff₀ (by positivity : 0 < (κ:ℝ)+1)).mp (lh.trans_le (min_le_right ..))])
  have g := small v
  refine ⟨F r,h,by rw [e]; exact mem_image_of_mem F i,g.1,ph,by rwa [← dist_eq_norm],?_⟩
  have f : ρ < √(r2 (F r)) := g.2
  rw [PiLp.sub_apply,zero,sub_zero,ordinate (a r i 0)]
  exact (mul_le_mul_of_nonneg_left k p.le).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right f.le (abs_nonneg (sin r.2))])


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
