/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakRates

/-! # Energy release per reaction before a horizon -/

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

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem instantaneous (r : Physical d L hi α K) (A : Set Space) (t : ℝ) :
    power r A t =
      Q * Stability.count v.a.p b.P r.cells A t +
        (∫ z in A, Operation.lossK v.a.p b.P (r.cells t z)) - Inventory.birth r A t := by
  have j := Charged.meter_space r (Operation.events_meter v.a.p b.box) t
  have g := Charged.meter_space r (Operation.loss_meter v.a.p b.box) t
  have i := Charged.meter_space r (Operation.produced_meter v.a.p b.box) t
  refine (integral_sub ((j.integrableOn.const_mul Q).add g.integrableOn) i.integrableOn).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (j.integrableOn.const_mul Q) g.integrableOn,integral_const_mul]
  rfl

theorem energy_floor (r : Physical d L hi α K) (A : Set Space)
    (p : t ∈ Icc (0:ℝ) 10) :
    (Q-3900)*Stability.burn v.a.p b.P r.cells A t ≤
      ∫ s in Ioc (0:ℝ) t, power r A s := by
  have j : IntervalIntegrable (Stability.count v.a.p b.P r.cells A) volume 0 t :=
    Charged.meter_interval r (Operation.events_meter v.a.p b.box) p A
  have g := Charged.meter_interval r (Operation.loss_meter v.a.p b.box) p A
  have i : IntervalIntegrable (Inventory.birth r A) volume 0 t :=
    Charged.meter_interval r (Operation.produced_meter v.a.p b.box) p A
  have l : 0 ≤ ∫ s in (0:ℝ)..t, ∫ z in A, Operation.lossK v.a.p b.P (r.cells s z) := by
    apply intervalIntegral.integral_nonneg p.1
    intro s _
    apply integral_nonneg
    exact fun z => ((Operation.loss_meter v.a.p b.box).bound _ (r.packed_cells.packed s z)).1
  rw [← intervalIntegral.integral_of_le p.1]
  simp_rw [instantaneous]
  rw [intervalIntegral.integral_sub ((j.const_mul Q).add g) i,
    intervalIntegral.integral_add (j.const_mul Q) g,intervalIntegral.integral_const_mul]
  have h := Inventory.born_le r A p
  unfold Stability.burn at h ⊢
  linarith only [l,h]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
