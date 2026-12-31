/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryReach

/-! # Error in the local fast-ion kinetic balance after relaxation -/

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


namespace Inventory

variable {A : Set Space} {R K t : ℝ}

def power (r : Physical d L hi α K) (A : Set Space) (t : ℝ) :=
  ∫ z in A, Operation.produced v.a.p b.P (r.cells t z) - Operation.deposit v.a.p (r.cells t z)

theorem Probe.balance (n : Reaches b.P L R) (o : Probe A (heat R))
    (r : Physical d L hi α K) {V : RelJump.Square} {D : Species.Phase → ℝ}
    (m : volume A ≠ ⊤) (p : Bound D η)
    (e : ∀ᵐ z, ∀ᵐ u ∂Species.μ, V (z,u) = rawLaw v.a.p b.P (r.cells t z) u - D (z,u)) :
    |power r A t - o.op V| ≤ ‖o.op‖*η := by
  have fi : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact m.lt_top⟩
  have h := Charged.moment_bound p (heat_mem R)
  have j := (h.1.restrict A).integrable (by norm_num)
  have f : Integrable (fun z => Operation.produced v.a.p b.P (r.cells t z) -
      Operation.deposit v.a.p (r.cells t z)) := (Charged.meter_space r (Operation.produced_meter v.a.p b.box) t).sub
    (Charged.meter_space r (Operation.deposit_meter v.a.p b.box) t)
  have eq : o.op V = power r A t - ∫ z in A, Charged.moment D (heat R) z := by
    rw [o.apply,power,← integral_sub f.integrableOn j]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae e,ae_restrict_of_ae (Onset.sections p.mem)] with z e g
    have a := n.balance v.a.p (r.packed_cells.packed t z)
    erw [← a.2,Charged.moment,Charged.moment,
      ← integral_sub a.1 (g.integrable_mul (heat_mem R))]
    apply integral_congr_ae
    filter_upwards [e] with u e
    rw [Pi.mul_apply,e,sub_mul]
  rw [eq,sub_sub_cancel]
  exact o.estimate p

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
