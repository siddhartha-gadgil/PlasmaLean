/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitDomain

/-! # Thermal inventories and vanishing spatial currents outside the observed gas -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

theorem packed_cells : Operation.Cells b.P (b.P.A+10*b.N) L r.cells :=
  ⟨r.traces.meas,fun t z => ⟨b.box,r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩⟩

theorem moments : r.system.Moments r.input.powers :=
  Operation.moments r.thermal r.packed_cells

theorem vacuum (h : d.Preserved y r.cells) (k : ObservationDomain v W w Λ A D)
    {t : ℝ} (ht : t ∈ I) {z : Space} (i : z ∉ A) : r.system.Vacant t z := by
  have n : Spatial.back z ∉ scaledOuter v.v Λ := by
    change Dilation.back Λ (Spatial.back z) ∉ core v.v.S v.v.w
    rw [CompleteRun.scale_back]
    exact fun j => i (k.contains j)
  have m : Spatial.back z ∉ scaledInner v.v Λ :=
    fun q => n (v.v.dom.nested q)
  apply Operation.vacant r.thermal
  change r.cells t (Spatial.back z) = 0
  rw [h.cells _ ht (k.quiet z i),unmixed,ite_eq_right m,ite_eq_right n]

theorem zero_flux (h : d.Preserved y r.cells) (k : ObservationDomain v W w Λ A D)
    {t : ℝ} (ht : t ∈ I) {z : Space} (i : z ∉ A) (j : Fin 4) :
    r.system.flux j t z = 0 ∧ r.system.energyFlux j t z = 0 := by
  have o := r.vacuum h k ht i
  refine ⟨o.quiet j,?_⟩
  rw [SI.System.phase_energyFlux,o j,integral_zero_measure]

theorem zero_lab (h : d.Preserved y r.cells) (k : ObservationDomain v W w Λ A D)
    {t : ℝ} (ht : t ∈ I) {z : Space} (i : z ∉ A) :
    r.input.state.signals.flux t z = 0 := by
  change r.system.rate t z = 0
  simp only [SI.System.rate,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => (r.zero_flux h k ht i j).2

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
