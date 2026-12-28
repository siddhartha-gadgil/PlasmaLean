/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticPrimitive

/-! # A geometric upper bound for the incident winding current -/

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

variable {τ b ρ M : ℝ} {κ : ℝ≥0}

/-- A current coefficient determined by the chosen cover of the
outer surface. The estimate does not involve any angle derivatives. -/
def periodFactor (κ : ℝ≥0) : ℝ := (2*(2*(κ:ℝ))) * (2*π)^2 / pulsePermeability

/-- A uniform normalized bound on the total outer trace controls the
incident winding current on every member of the covered family. -/
theorem Shape.linked_upper (d : Device τ b) (sh : Shape κ ρ d.v d.H)
    (p : 0 < M) (upper : ∀ q, ‖d.F q‖ ≤ M) :
    |linked d.v d.H pulsePermeability| ≤ d.l * M * periodFactor κ := by
  obtain ⟨Ω,vac,sub,ej⟩ := d.wall.pressure.2.2.1
  have mem (u) := sub (d.v.dom.outside (mem_range_self u)).2
  have grad (u) := d.v.correction.grad (torusMap d.v.S d.v.w u)
    (fun h => pathComponentIn_subset h (mem_range_self u))
  obtain ⟨G,px,pt,dG⟩ :=
    corrected_primitive d.v.dom.outer vac mem d.v.correction.cu grad d.outer
  have ext (u) : (d.H + d.v.correction.Y) (torusMap d.v.S d.v.w u) = d.l • d.F u := by
    have ev (x : ↥d.K) : jetValue d.j x = d.H x := by rw [ej,jetValue_vacuum vac sub]
    have k := d.v.trace₄ u
    rw [ev] at k
    exact k
  have pl := d.wall.pressure.1
  have s : |toroidalPeriod d.H d.v.S d.v.w 0 / (2*π)| ≤
      d.l * M * ((2*(2*κ):ℝ≥0):ℝ) * (2*π) := by
    refine sh.2.1.period d.v.dom.outer (mul_pos pl p) px ?_ ?_
    · intro q
      rw [pt,div_mul_cancel₀ _ two_pi_pos.ne']
    intro q
    refine ⟨innerSL ℝ ((d.H + d.v.correction.Y) (torusMap d.v.S d.v.w q)),?_,dG q⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_pos pl p).le
    intro w
    rw [innerSL_apply_apply,Real.norm_eq_abs,ext]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg pl.le]
    gcongr
    exact upper q
  rw [abs_div,abs_of_pos two_pi_pos,div_le_iff₀ two_pi_pos] at s
  rw [linked,abs_div,abs_of_pos pulsePermeability_pos,periodFactor]
  push_cast at s
  exact (div_le_div_of_nonneg_right s pulsePermeability_pos.le).trans_eq (by ring)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
