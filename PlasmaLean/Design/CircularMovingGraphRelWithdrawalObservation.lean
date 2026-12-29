/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalMeasured

/-! # Measured controller bounds for each positive-time prefix of a protected run -/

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

/-- For physical readings in keV and event counts multiply every
quantity, including the initial electron count, by 10²⁰. -/
def Lower (mass t exhaust events converted radiated : ℝ) : Prop :=
  max (14.75*mass*t) (3150*events + 0.07*mass*t) < exhaust ∧
  0.9*converted < exhaust ∧
  0.03*mass*t < exhaust + radiated - converted

variable {τ b c ε Λ tol t : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)
    {D : Set Space}

variable (p : 0 < Λ) (sub : D ⊆ quietCore d.v (SI.light*Λ))
    (hc : P.c = c) (hq : P.q = 0.01)

include p sub


include hc hq

theorem measured_prefix (pos : 0 < volume.real D) (ht : t ∈ Ioc 0 10) :
    Lower (volume.real D) t
      (cumulative r.cells (Operation.extracted d.a.p P) D t)
      (cumulative r.cells (Operation.events d.a.p P) D t)
      (cumulative r.cells (Operation.deposit d.a.p) D t)
      (cumulative r.cells (Operation.radiation d.a.p) D t) ∧
    0.03*volume.real D*t < carrierChange r D t := by
  have h := Ioc_subset_Icc_self ht
  rw [Lower,cooling_reading r p sub hc hq h,count_reading r p sub hc hq h,
    conversion_reading r p sub h,free_reading r p sub h,change_reading r p sub h]
  obtain ⟨a,b,e,f⟩ := x.withdrawal_prefix ht
  obtain ⟨a₁,a₂⟩ := max_lt_iff.mp a
  unfold Control.controllerOutput Control.radiatedEnergy at *
  unfold Control.carrierDrop
  refine ⟨⟨max_lt ?_ ?_,?_,?_⟩,?_⟩
  · linarith only [mul_lt_mul_of_pos_left a₁ pos]
  · linarith only [mul_lt_mul_of_pos_left a₂ pos]
  · linarith only [mul_lt_mul_of_pos_left b pos]
  · linarith only [mul_lt_mul_of_pos_left e pos]
  · linarith only [mul_lt_mul_of_pos_left f pos]

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
