/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalClosing

/-! # A positive interval of poloidal centres at the dilation scale -/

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
open Conduction.Transit
namespace Bands

variable {κ : ℝ≥0} {ρ R K d : ℝ} {x n : Space} {q : Plane}
    {Ψ : Space ≃ₜ Space} {j : CurvedFace}


def window := Icc (0:ℝ) (2*π)

theorem window_meas : MeasurableSet window := measurableSet_Icc

theorem window_size : volume.real window = 2*π := by
  rw [window,Real.volume_real_Icc,sub_zero,max_eq_left two_pi_pos.le]

theorem near_interval (pd : 1 ≤ d) {a : ℝ} (ha : a ∈ window) :
    ∃ V ⊆ window, MeasurableSet V ∧ volume.real V = d⁻¹ ∧
      ∀ v ∈ V, d*dist a v ≤ 1 := by
  have p : 0 < d := lt_of_lt_of_le zero_lt_one pd
  have b : 0 < d⁻¹ := by positivity
  have j := inv_le_one_of_one_le₀ pd
  have e := mul_inv_cancel₀ p.ne'
  have l := Real.pi_gt_three
  obtain ⟨h,k⟩ := ha
  rcases le_total a π with u|u
  · refine ⟨Icc a (a+d⁻¹),Icc_subset_Icc h (by linarith),measurableSet_Icc,?_,?_⟩
    · rw [Real.volume_real_Icc,add_sub_cancel_left,max_eq_left b.le]
    rintro v ⟨x,y⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr x)]
    exact (mul_le_mul_of_nonneg_left (by linarith : -(a-v) ≤ d⁻¹) p.le).trans_eq e
  refine ⟨Icc (a-d⁻¹) a,Icc_subset_Icc (by linarith) k,measurableSet_Icc,?_,?_⟩
  · rw [Real.volume_real_Icc,sub_sub_cancel,max_eq_left b.le]
  rintro v ⟨x,y⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr y)]
  exact (mul_le_mul_of_nonneg_left (by linarith : a-v ≤ d⁻¹) p.le).trans_eq e


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
