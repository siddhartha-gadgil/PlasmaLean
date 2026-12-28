/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticLongitude

/-! # Detection of the winding current by the actual outer trace -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

variable {τ b : ℝ}

/-- Tangential component of the normalized outer trace, paired with
the longitude tangent and converted to current per unit amplitude. -/
def outerPeriod (d : Device τ b) (u : AnglePoint) : ℝ :=
  2*π * ⟪d.F u, fderiv ℝ (torusMap d.v.S d.v.w) u (0,1)⟫ / pulsePermeability

/-- The actual signed linked current equals the reference amplitude
times the signed normalized trace period at some point. The correction
is an exact differential and therefore contributes no period. -/
theorem linked_exact (d : Device τ b) :
    ∃ u : AnglePoint, linked d.v d.H pulsePermeability = d.l * outerPeriod d u := by
  obtain ⟨Ω,vac,sub,ej⟩ := d.wall.pressure.2.2.1
  have mem (u) := sub (d.v.dom.outside (mem_range_self u)).2
  have grad (u) := d.v.correction.grad (torusMap d.v.S d.v.w u)
    (fun h => pathComponentIn_subset h (mem_range_self u))
  obtain ⟨u,e⟩ := longitude_exact d.v.dom.outer vac mem d.v.correction.cu grad
  have ext : (d.H + d.v.correction.Y) (torusMap d.v.S d.v.w u) = d.l • d.F u := by
    have ev (x : ↥d.K) : jetValue d.j x = d.H x := by rw [ej,jetValue_vacuum vac sub]
    have k := d.v.trace₄ u
    rw [ev] at k
    exact k
  rw [ext,real_inner_smul_left,div_eq_iff two_pi_pos.ne'] at e
  refine ⟨u,?_⟩
  rw [linked,e,outerPeriod]
  ring

/-- An upper bound using just the normalized field strength on the
outer face and the corresponding longitude speed. -/
theorem outerPeriod_le (d : Device τ b) (u : AnglePoint) :
    |outerPeriod d u| ≤
      2*π * ‖d.F u‖ * ‖fderiv ℝ (torusMap d.v.S d.v.w) u (0,1)‖ / pulsePermeability := by
  rw [outerPeriod,abs_div,abs_mul,abs_of_pos two_pi_pos,abs_of_pos pulsePermeability_pos,
    mul_assoc (2*π)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) two_pi_pos.le)
      pulsePermeability_pos.le

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
