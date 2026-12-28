/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentSecant

/-! # Short angular steps with a uniform transverse component -/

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


abbrev square := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

private theorem sine (p : 0 < h) (l : h ≤ π/2) : h ≤ 2*|sin h| := by
  have k := Real.mul_abs_le_abs_sin (x:=h) (by rwa [abs_of_pos p])
  rw [abs_of_pos p] at k
  have e : π/2 * (2/π * h) = h := by field_simp
  exact e.symm.le.trans (mul_le_mul (show π/2 ≤ 2 by linarith [Real.pi_le_four]) k
    (by positivity) (by positivity))

theorem step_angle (m : q ∈ square) (z : sin q.2 = 0)
    (p : 0 < h) (l : h ≤ π/2) :
    ∃ r ∈ square, dist r q = h ∧ h ≤ 2*|sin r.2| := by
  have c : |cos q.2| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,cos_sq',z]
    norm_num
  have qd (r : ℝ) : dist (q.1,r) q = |r-q.2| := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
  have k := sine p l
  rcases le_total q.2 π with a|a
  · refine ⟨(q.1,q.2+h),⟨m.1,by linarith [m.2.1],by linarith⟩,?_,?_⟩
    · rw [qd,add_sub_cancel_left,abs_of_pos p]
    simpa only [sin_add,z,zero_mul,zero_add,abs_mul,c,one_mul] using k
  refine ⟨(q.1,q.2-h),⟨m.1,by linarith,by linarith [m.2.2]⟩,?_,?_⟩
  · rw [qd,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos p]
  simp only [sin_sub,z,zero_mul,zero_sub,abs_neg,abs_mul,c,one_mul]
  exact k


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
