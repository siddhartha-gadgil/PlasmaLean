/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronRateFlux
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointSlots

/-! # Active neutron shell and nonnegative emission -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def band := {p : Space | ‖p‖ ∈ Ioo (110000:ℝ) 215000}

theorem band_meas : MeasurableSet band := measurable_norm measurableSet_Ioo

theorem neutron_slot {P : Parameters} {D L : ℝ} {U : Cell} (a : Packed P D L U)
    (b : Calibrated) :
    ∀ᵐ p, 0 ≤ rawLaw b P U (5,p) ∧
      (p ∉ band → rawLaw b P U (5,p) = 0) ∧
      (Kernel.kineticTest Collision.N p ∉ Ioo (11489:ℝ) 16290 → rawLaw b P U (5,p) = 0) := by
  have h := (outlet_neutron.regular P U).2.2.nonneg
  filter_upwards [Gross.Tree.Kinetic.Joint.slots a b,birth_annulus P U,(birth_shells P U).2,h]
    with p j k l m
  have f := j.2.2.2
  have g : 0 < (10:ℝ)^20 := by norm_num
  have u : Local.Reaction.density P Local.neutron U p = 0 → rawLaw b P U (5,p) = 0 := by
    intro e
    rw [e,mul_zero] at f
    exact (mul_eq_zero.mp f).resolve_left g.ne'
  exact ⟨nonneg_of_mul_nonneg_right (f.symm ▸ mul_nonneg (strength_nonneg a b) m) g,
    fun x => u (k x).2,fun x => u (l x)⟩

theorem band_mem (f : Continuous q) :
    MemLp (band.indicator q) 2 volume := by
  have j : band ⊆ closedBall (0:Space) 215000 := fun _ i => mem_closedBall_zero_iff.mpr i.2.le
  exact (memLp_indicator_iff_restrict band_meas.nullMeasurableSet).mpr
    ((memLp_two_iff_integrable_sq f.aestronglyMeasurable).mpr
      (((f.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall ..)).mono_set j))

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
