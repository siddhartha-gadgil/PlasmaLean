/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitVacuum
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRecord

/-! # Global spatial path laws for the smooth experiment on one physical observation domain -/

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

theorem ObservationDomain.window (k : ObservationDomain v W w Λ A D)
    {J : ℝ → Space → Space} (off : ∀ t ∈ I, ∀ z ∉ A, J t z = 0) :
    Gross.Clock.Window D (Dilation.back (SI.light*Λ) ⁻¹' v.W) A J :=
  ⟨k.regular,subset_closure.trans k.sub,k.compact,k.inside,fun t ht => ae_of_all _ (off t ht)⟩

namespace Measurement
variable (r : Measurement d)
variable (h : d.Preserved y r.cells)
variable (k : ObservationDomain v W w Λ A D)
include h k

theorem recorded : Recorded D r.system r.input.state.signals := by
  have n := k.live d.length
  have mw := v.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  obtain ⟨M,e,g⟩ := r.system.balances r.input.powers mw r.moments
  constructor
  · intro i
    obtain ⟨N,l⟩ := r.system.particles i
    exact ⟨n,_,_,_,_,k.window (J:=r.system.flux i) (fun _ ht _ a => (r.zero_flux h k ht a i).1),
      Channel.mk l (fun t _ => ae_of_all _ (number_speed r.system i t))⟩
  · intro i
    obtain ⟨N,l⟩ := r.system.energy i
    exact ⟨n,_,_,_,_,k.window (J:=r.system.energyFlux i)
      (fun _ ht _ a => (r.zero_flux h k ht a i).2),
      Channel.mk l (fun t _ => ae_of_all _ (energy_speed r.system i t))⟩
  · intro i
    exact ⟨n,_,_,_,_,k.window (J:=r.input.state.signals.current i)
      (fun _ ht _ a => (r.zero_flux h k ht a (position i)).1),
      Channel.mk (g i) (fun t _ => ae_of_all _ (number_speed r.system (position i) t))⟩
  exact ⟨n,_,_,_,_,k.window (J:=r.input.state.signals.flux) (fun _ ht _ a => r.zero_lab h k ht a),
    Channel.mk e (fun t _ => ae_of_all _ (lab_speed r.system t))⟩

/-- Each scalar stock admits a finite spatial path law including the
endpoints and the two parts of the signed source. This statement
does not identify the phase trajectories or their conditional drifts. -/
theorem histories : Histories D r.system r.input.state.signals :=
  (r.recorded h k).histories

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
