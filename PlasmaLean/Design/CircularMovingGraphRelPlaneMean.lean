/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneRecover

/-! # Continuous representatives from interval averages -/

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

namespace Offset

variable {g f : ℝ → ℝ} {a b w : ℝ}


def mean (f : ℝ → ℝ) (x r : ℝ) :=
  (∫ y in Ioo (x-r) (x+r), f y) / (2*r)

theorem mean_near (c : Continuous f) {u x r C : ℝ} (pr : 0 < r)
    (m : ∀ y ∈ Ioo (x-r) (x+r), |f y - u| ≤ C) :
    |mean f x r - u| ≤ C := by
  have k : volume.real (Ioo (x-r) (x+r)) = 2*r := by
    rw [Real.volume_real_Ioo,max_eq_left (by linarith)]
    ring
  have j : IntegrableOn f (Ioo (x-r) (x+r)) := c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have b := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (f:=fun y => f y-u) (s:=Ioo (x-r) (x+r)) measure_Ioo_lt_top
    (C:=C) (fun y hy => by rw [Real.norm_eq_abs];exact m y hy)
  rw [integral_sub j (integrableOn_const measure_Ioo_lt_top.ne),setIntegral_const,smul_eq_mul,k,
    Real.norm_eq_abs] at b
  rw [mean,div_sub' (by positivity : (2:ℝ)*r ≠ 0),abs_div,abs_of_pos
    (by positivity : 0 < 2*r),div_le_iff₀ (by positivity)]
  exact b

theorem limit (c : Continuous f) {x : ℝ} (hx : x ∈ Ioo (-w) w)
    (e : ∀ᵐ y ∂volume.restrict (Ioo (-w) w), f y = g y) :
    Tendsto (mean g x) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pe
  obtain ⟨δ,pd,h⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=x)) (ε/2) (half_pos pe)
  have a : 0 < min (w-x) (x+w) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds pd).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds a).filter_mono nhdsWithin_le_nhds] with r pr d l
  have sub : Ioo (x-r) (x+r) ⊆ Ioo (-w) w := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨b,u⟩ := lt_min_iff.mp l
    exact ⟨by linarith,by linarith⟩
  have q : mean f x r = mean g x r :=
    congrArg (· / (2*r)) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset sub e))
  rw [← q,Real.dist_eq]
  refine (mean_near c (show 0 < r from pr) ?_).trans_lt (half_lt_self pe)
  intro y hy
  have h' : dist y x < δ := by
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  simpa only [Real.dist_eq] using (h h').le

end Offset

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
