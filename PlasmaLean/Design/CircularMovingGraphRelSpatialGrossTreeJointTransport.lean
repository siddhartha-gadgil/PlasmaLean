/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointInvert

/-! # Preserve the spatial flux and neutron source in the weak equation -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open MaxwellGroup (forced)
open Rel.Average (V Spacetime)

variable {a R : ℝ} {W : Set Space} {i : Fin 4}


variable {u : Cuts.Capped W} {κ : ℝ} {b : Calibrated} {P : Parameters}
    {w : ℝ → Space → Mild.Cell}


def rescaled (h : Space → ℝ) : Space → ℝ := fun v => h (ratio • v)

def spin (κ : ℝ) (h : Space → ℝ) (p : Space) :=
  (κ/‖p‖^3) * Bath.AngleTest.lap h p

theorem scaled_part (u : Cuts.Capped W) (h : Space → ℝ) :
    Cuts.part (dilated ratio u.f) h = dilated ratio (Cuts.part u.f (rescaled h)) := by
  funext t x p
  simp only [Cuts.part,rescaled,dilated,smul_inv_smul₀ ratio_pos.ne',smul_eq_mul]
  ring

theorem scaled_flux (e : Daughter u b P w 5 0 κ) (h : Space → ℝ) :
    Cuts.transport (dilated ratio u.f) (SI.speed 3) h =
      dilated ratio (Cuts.transport u.f u.V (rescaled h)) := by
  funext t x p
  have k := neutron_speed (ratio⁻¹ • p)
  rw [smul_inv_smul₀ ratio_pos.ne'] at k
  simp only [Cuts.transport,rescaled,dilated,smul_inv_smul₀ ratio_pos.ne',smul_eq_mul,k,
    e.velocity,smul_smul]
  rw [mul_left_comm]

theorem scaled_source (e : Daughter u b P w 5 0 κ) (h : Space → ℝ) :
    Cuts.forcing (dilated ratio u.f) (dilated ratio u.S) 0 (spin (neutronRate κ)) h =
      dilated ratio (Cuts.forcing u.f u.S u.A u.Ω (rescaled h)) := by
  funext t x p
  have k := rate_scale κ (ratio⁻¹ • p)
  rw [smul_inv_smul₀ ratio_pos.ne'] at k
  have l : Bath.AngleTest.lap (rescaled h) (ratio⁻¹ • p) = Bath.AngleTest.lap h p := by
    unfold rescaled
    simpa only [smul_inv_smul₀ ratio_pos.ne'] using lap_scale ratio h (ratio⁻¹ • p)
  simp only [Cuts.forcing,e.acceleration,e.scattering,Pi.zero_apply,map_zero,zero_add,
    dilated,rescaled,l,smul_inv_smul₀ ratio_pos.ne',smul_eq_mul,spin,k]
  ring

theorem neutron_law (e : Daughter u b P w 5 0 κ) (h : Space → ℝ) (c : ContDiff ℝ ∞ h) :
    PhaseMoment.Equation W (ratio*u.R) (Cuts.part (dilated ratio u.f) h)
      (Cuts.forcing (dilated ratio u.f) (dilated ratio u.S) 0 (spin (neutronRate κ)) h)
      (Cuts.transport (dilated ratio u.f) (SI.speed 3) h) := by
  rw [scaled_part,scaled_source e,scaled_flux e]
  intro f v d r x z y l
  simp only [test_scale ratio_pos]
  exact u.law (rescaled h) (by unfold rescaled; fun_prop) f v d r x z y l

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
