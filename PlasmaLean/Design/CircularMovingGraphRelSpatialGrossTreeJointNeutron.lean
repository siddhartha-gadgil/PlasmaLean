/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointScale

/-! # Normalize neutron momentum to the mass of the reference observer -/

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


/-- Both factors are rest energies expressed in keV. -/
def ratio : ℝ := masses 3 / masses 5

theorem ratio_pos : 0 < ratio := div_pos (masses_pos _) (masses_pos _)

theorem scaled_energy (p : Space) :
    Collision.H (masses 3) (ratio • p) = ratio * Collision.H (masses 5) p := by
  apply (sq_eq_sq₀ (Collision.H_pos (masses_pos _) _).le
    (mul_pos ratio_pos (Collision.H_pos (masses_pos _) _)).le).mp
  rw [Collision.H_sq,mul_pow,Collision.H_sq,norm_smul,Real.norm_of_nonneg ratio_pos.le,
    mul_pow,mul_add,← mul_pow ratio (masses 5)]
  rw [show ratio * masses 5 = masses 3 from div_mul_cancel₀ _ (masses_pos _).ne']

/-- Physical position and time are unchanged by this momentum
normalization. -/
theorem neutron_speed (p : Space) :
    SI.speed 3 (ratio • p) = restoreVelocity (V (masses 5)) p := by
  rw [si_speed]
  change SI.light • ((Collision.H (masses 3) (ratio • p))⁻¹ • (ratio • p)) =
    SI.light • ((Collision.H (masses 5) p)⁻¹ • p)
  rw [scaled_energy,mul_inv_rev,← smul_smul,inv_smul_smul₀ ratio_pos.ne']

/-- Angular diffusion commutes with momentum dilation. -/
theorem lap_scale (a : ℝ) (h : Space → ℝ) (p : Space) :
    Bath.AngleTest.lap (fun v => h (a • v)) p = Bath.AngleTest.lap h (a • p) := by
  have e (i) : Bath.AngleTest.curve (fun v => h (a • v)) i p =
      Bath.AngleTest.curve h i (a • p) := by
    funext t
    exact congrArg h (map_smul (Bath.turnLinear t (i,true)) a p).symm
  simp only [Bath.AngleTest.lap,e]

def neutronRate (κ : ℝ) : ℝ := κ * ratio^3

theorem rate_scale (κ : ℝ) (p : Space) :
    neutronRate κ / ‖ratio • p‖^3 = κ / ‖p‖^3 := by
  rw [neutronRate,norm_smul,Real.norm_of_nonneg ratio_pos.le,mul_pow,mul_comm κ,
    mul_div_mul_left _ _ (pow_ne_zero _ ratio_pos.ne')]

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
