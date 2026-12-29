/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatTracks

/-! # All four output histories on the same measured initial count -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

structure Report (x : Zone v.a c 1) (y : Zone v.a c 0.9)
    (P : Parameters) (Λ : ℝ) (U : ℝ → Space → Cell) : Prop where
  positive : 0 < Λ
  launch : |electrons U - (coreMass v (SI.light*Λ) + shellMass v (SI.light*Λ))| ≤ allowance v Λ
  exhaust : Follows v Λ U (Operation.extracted v.a.p P)
    x.control.controllerOutput y.control.controllerOutput
  radiation : Follows v Λ U (Operation.radiation v.a.p)
    x.control.radiatedEnergy y.control.radiatedEnergy
  conversion : Follows v Λ U (Operation.deposit v.a.p)
    x.control.convertedEnergy y.control.convertedEnergy
  events : Follows v Λ U (Operation.events v.a.p P) x.s.burn y.s.burn

include g in
theorem report (C : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, ∀ {w W S₀ rate}
      (d : BalancedPulse b₀ W S₀ w Λ L F hi rate) {U}, Trace d.profile d.evolution U →
      Compared U x y Λ (C*Λ^2) → Report x y b₀.P Λ U := by
  obtain ⟨_,_,hc,hq,_⟩ := b₀.compatible
  have e := channel g C (Operation.extracted_meter v.a.p b₀.box)
    (extracted _ _ _ _) x.control.continuous_C y.control.continuous_C
    (fun _ ht => (Operation.reference_extracted (inventory x) hc hq ht).trans (one_mul _))
    (fun _ ht => Operation.reference_extracted (inventory y) hc hq ht)
  have b := channel g C (Operation.radiation_meter v.a.p b₀.box)
    (radiation _ _ _ _) x.control.continuous_B y.control.continuous_B
    (fun _ ht => (Operation.reference_rad (inventory x) ht).trans (one_mul _))
    (fun _ ht => Operation.reference_rad (inventory y) ht)
  have k := channel g C (Operation.deposit_meter v.a.p b₀.box)
    (deposit _ _ _ _) x.control.continuous_convertedRate y.control.continuous_convertedRate
    (fun _ ht => (Operation.reference_alpha (inventory x) ht).trans (one_mul _))
    (fun _ ht => Operation.reference_alpha (inventory y) ht)
  have n := channel g C (Operation.events_meter v.a.p b₀.box)
    (events _ _ _ _) x.control.r.cR y.control.r.cR
    (fun _ ht => (Operation.reference_events (inventory x) hc hq ht).trans (one_mul _))
    (fun _ ht => Operation.reference_events (inventory y) hc hq ht)
  filter_upwards [budget_room v C,e,b,k,n] with Λ ha he hb hk hn w W S₀ rate d U tr h
  refine ⟨d.length,(stock_error d tr h).trans ha,he d tr h,hb d tr h,hk d tr h,?_⟩
  have v := hn d tr h
  refine ⟨v.start,x.s.zb,y.s.zb,v.regular,?_⟩
  intro u t i j le
  rw [x.s.events i,x.s.events j,y.s.events i,y.s.events j]
  exact v.inc i j le

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
