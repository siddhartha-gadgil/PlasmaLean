/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneReading

/-! # A shadow on a fixed meridional plane -/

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

namespace Sections


def shadow (x : Space) : Cone.Tangent := (slice.symm x).1

theorem distance_shadow (u : Cone.Tangent) (s : ℝ) (x : Space) :
    dist u (shadow x) ≤ dist (slice (u,s)) x := by
  obtain ⟨⟨v,t⟩,rfl⟩ := slice.surjective x
  simp only [shadow,MeasurableEquiv.symm_apply_apply,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three]
  simp only [PiLp.sub_apply,slice_zero,slice_one,slice_two]
  linarith only [sq_nonneg ‖s-t‖]

def radial (x : Cone.Tangent) : ℝ := ((1+‖x‖^2)^2)⁻¹

theorem radial_nonneg (x : Cone.Tangent) : 0 ≤ radial x := by unfold radial; positivity

theorem radial_integrable : Integrable radial := by
  have h : (Module.finrank ℝ Cone.Tangent : ℝ) < 4 := by norm_num [Cone.Tangent]
  have k := integrable_rpow_neg_one_add_norm_sq (μ:=volume) h
  rw [show (-(4:ℝ) / 2) = -((2:ℕ):ℝ) by norm_num] at k
  refine k.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖^2),Real.rpow_natCast,radial]

theorem radial_lower {x y : Cone.Tangent} {C : ℝ} (h : dist x y ≤ C) :
    1 ≤ (1 + C^2)^2 * radial (x-y) := by
  rw [dist_eq_norm] at h
  rw [radial,← div_eq_mul_inv,one_le_div (by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) 1) _

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
