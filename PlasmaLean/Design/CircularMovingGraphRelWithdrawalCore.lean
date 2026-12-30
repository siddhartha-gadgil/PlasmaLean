/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalCrossing
public import PlasmaLean.Design.CircularMovingGraphRelStockChannels

/-! # Withdrawal and conversion in an observed protected volume -/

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


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}


/-- Cumulative controller extraction less the kinetic energy converted
from fast helium. The physical scale is 10²⁰ keV in this volume. -/
def signal (D : Set Space) (t : ℝ) :=
  cumulative r.cells (Operation.extracted d.a.p P) D t -
    cumulative r.cells (Operation.deposit d.a.p) D t

variable (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01)

include p sub


theorem conversion_reading (ht : t ∈ Retain.I) :
    cumulative r.cells (Operation.deposit d.a.p) D t =
      volume.real D * x.control.convertedEnergy t := by
  apply read_total r p sub ht
  intro w hw
  exact (Operation.reference_alpha (inventory x) hw).trans (one_mul _)

include hc hq

theorem signal_reading (ht : t ∈ Retain.I) :
    signal r D t = volume.real D * x.control.excessHeat t := by
  rw [signal,cooling_reading r p sub hc hq ht,conversion_reading r p sub ht,
    Control.excessHeat,Control.controllerOutput,mul_sub]

theorem signal_balance (ht : t ∈ Retain.I) :
    signal r D t + cumulative r.cells (Operation.radiation d.a.p) D t =
      volume.real D * (x.control.k 0 - (x.control.k t + 22.5*x.control.ash t)) := by
  rw [signal_reading r p sub hc hq ht,free_reading r p sub ht,← mul_add]
  congr 1
  change x.control.controllerOutput t - x.control.convertedEnergy t + x.control.radiatedEnergy t =
    x.control.carrierDrop t
  linarith only [x.control.carrier_balance ht]

theorem signal_crossing (pos : 0 < volume.real D) : Control.Crosses (signal r D) := by
  obtain ⟨w,h,z,before,after,unique⟩ := x.withdrawal_crossing
  have k : w ∈ Retain.I := ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨w,h,?_,?_,?_,?_⟩
  · rw [signal_reading r p sub hc hq k,z,mul_zero]
  · intro v hv
    rw [signal_reading r p sub hc hq (show v ∈ Retain.I from ⟨hv.1.le,hv.2.le.trans k.2⟩)]
    exact mul_pos pos (before v hv)
  · intro v hv
    rw [signal_reading r p sub hc hq (show v ∈ Retain.I from ⟨k.1.trans hv.1.le,hv.2⟩)]
    exact mul_neg_of_pos_of_neg pos (after v hv)
  · intro v hv
    rw [signal_reading r p sub hc hq (Ioc_subset_Icc_self hv),
      mul_eq_zero,or_iff_right pos.ne',unique v hv]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
