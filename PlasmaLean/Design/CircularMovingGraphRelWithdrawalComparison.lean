/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalChannel

/-! # One device threshold for controller, radiation, conversions, events and actual initial count -/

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

structure Comparison : Prop where
  positive : 0 < Λ
  launch : |initial r - (coreMass d (SI.light*Λ) + shellMass d (SI.light*Λ))| ≤ allowance d Λ
  exhaust : follows r (Operation.extracted d.a.p P) x.control.controllerOutput y.control.controllerOutput
  radiation : follows r (Operation.radiation d.a.p) x.control.radiatedEnergy y.control.radiatedEnergy
  conversion : follows r (Operation.deposit d.a.p) x.control.convertedEnergy y.control.convertedEnergy
  events : follows r (Operation.events d.a.p P) x.s.burn y.s.burn

theorem comparison (hc : P.c = c) (hq : P.q = 0.01) :
    ∀ᶠ Λ in atTop, ∀ r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol,
      Comparison r := by
  have l : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop := tendsto_id.const_mul_atTop light_pos
  have a := l.eventually (relative_error d (max (phaseCap P N L) 1)
    (show (0:ℝ) < 0.000001 by norm_num))
  have e := channel (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C)
    (Operation.extracted_meter d.a.p) x.control.continuous_C y.control.continuous_C
    (fun _ ht => (Operation.reference_extracted (inventory x) hc hq ht).trans (one_mul _))
    (fun _ ht => Operation.reference_extracted (inventory y) hc hq ht)
  have b := channel (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C)
    (Operation.radiation_meter d.a.p) x.control.continuous_B y.control.continuous_B
    (fun _ ht => (Operation.reference_rad (inventory x) ht).trans (one_mul _))
    (fun _ ht => Operation.reference_rad (inventory y) ht)
  have k := channel (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C)
    (Operation.deposit_meter d.a.p) x.control.continuous_convertedRate y.control.continuous_convertedRate
    (fun _ ht => (Operation.reference_alpha (inventory x) ht).trans (one_mul _))
    (fun _ ht => Operation.reference_alpha (inventory y) ht)
  have n := channel (d:=d) (ε:=ε) (tol:=tol) (x:=x) (y:=y) (P:=P) (P₀:=P₀) (R:=R)
    (N:=N) (Q:=Q) (L:=L) (s:=s) (rate:=rate) (C:=C)
    (Operation.events_meter d.a.p) x.control.r.cR y.control.r.cR
    (fun _ ht => (Operation.reference_events (inventory x) hc hq ht).trans (one_mul _))
    (fun _ ht => Operation.reference_events (inventory y) hc hq ht)
  filter_upwards [eventually_gt_atTop 0,a,e,b,k,n] with Λ p ha he hb hk hn r
  refine ⟨p,(initial_error r p).trans ha,he r,hb r,hk r,?_⟩
  have v := hn r
  refine ⟨v.start,x.s.zb,y.s.zb,v.regular,?_⟩
  intro u t i j le
  rw [x.s.events i,x.s.events j,y.s.events i,y.s.events j]
  exact v.inc i j le

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
