/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnLedgerRates

/-! # Prefix availability and absorbed-energy gain for a reference pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Set MeasureTheory

/-- All integrals count energy per initial electron in keV. -/
def input (x : ℝ → State) (S : ℝ) := 50 + ∫ t in (0:ℝ)..S, (x t).H
def fusion (x : ℝ → State) (S : ℝ) := ∫ t in (0:ℝ)..S, 17589*(x t).R
def netDeposit (x : ℝ → State) (S : ℝ) := ∫ t in (0:ℝ)..S, (x t).D-(x t).L

/-- Scalar hypotheses on a reference pulse. -/
structure Pulse (x : ℝ → State) (S : ℝ) : Prop where
  duration : S ∈ Icc 0 10
  initial : (x 0).b = 0 ∧ (x 0).fast = 0 ∧ (x 0).lost = 0
  rates : ∀ t ∈ Icc 0 S, Rates x t
  bounds : ∀ t ∈ Icc 0 S, (x t).Bounds
  burn : IntervalIntegrable (fun t => (x t).R) volume 0 S
  charge : IntervalIntegrable (fun t => (x t).L) volume 0 S

namespace Pulse
variable {x : ℝ → State} {S : ℝ} (p : Pulse x S)
include p

theorem transfer :
    (∫ t in (0:ℝ)..S, (x t).J) = (x S).b-(x S).fast := by
  have a (t : ℝ) (ht : t ∈ Icc 0 S) := (p.rates t ht).fast
  have i : IntervalIntegrable (fun t => (x t).J) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.duration.1]
    exact fun t ht => ((a t ht).continuousAt.const_mul 4).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => a t (by rwa [uIcc_of_le p.duration.1] at ht)) (p.burn.sub i)
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (p.rates t (by rwa [uIcc_of_le p.duration.1] at ht)).burn) p.burn
  rw [intervalIntegral.integral_sub p.burn i,b,p.initial.1,p.initial.2.1] at e
  linarith

theorem availability :
    (∫ t in (0:ℝ)..S, (x t).D+22.5*(x t).J) = 3422.5*((x S).b-(x S).fast) ∧
    (∫ t in (0:ℝ)..S, (x t).D+22.5*(x t).J) ≤ 3500*(x S).b := by
  have e : (∫ t in (0:ℝ)..S, (x t).D+22.5*(x t).J) =
      ∫ t in (0:ℝ)..S, 3422.5*(x t).J := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.duration.1]
    intro t ht
    dsimp only
    rw [(p.bounds t ht).deposit]
    ring
  have h := p.bounds S (right_mem_Icc.mpr p.duration.1)
  rw [e,intervalIntegral.integral_const_mul,p.transfer]
  exact ⟨rfl,by linarith [h.fast.1,h.ash.1,h.stock]⟩

theorem absorbed : 50 ≤ input x S ∧ input x S ≤ 55 := by
  have i : IntervalIntegrable (fun t => (x t).H) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.duration.1]
    exact fun t ht => (((p.rates t ht).exhaust (p.bounds t ht)).1.continuousAt.div_const 2).continuousWithinAt
  have j : IntervalIntegrable (fun _ => (1:ℝ)/2) volume 0 S := intervalIntegrable_const
  have e := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t => 1/2-(x t).H)
    p.duration.1 (fun t ht => by unfold State.H; linarith [(p.bounds t ht).numbers.2.2.1])
  rw [intervalIntegral.integral_sub j i,intervalIntegral.integral_const,smul_eq_mul] at e
  unfold input
  constructor
  · apply le_add_of_nonneg_right
    exact intervalIntegral.integral_nonneg p.duration.1
      (fun t ht => by unfold State.H; linarith [(p.bounds t ht).numbers.2.1])
  · linarith [p.duration.2]

theorem outputs : fusion x S = 17589*(x S).b ∧
    netDeposit x S = 3400*((x S).b-(x S).fast)-(x S).lost := by
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (p.rates t (by rwa [uIcc_of_le p.duration.1] at ht)).burn) p.burn
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (p.rates t (by rwa [uIcc_of_le p.duration.1] at ht)).fuel) p.charge
  have i : IntervalIntegrable (fun t => 3400*(x t).J) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le p.duration.1]
    exact fun t ht => (((p.rates t ht).fast.continuousAt.const_mul 4).const_mul 3400).continuousWithinAt
  have e : netDeposit x S = ∫ t in (0:ℝ)..S, 3400*(x t).J-(x t).L := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le p.duration.1]
    intro t ht
    simp only [(p.bounds t ht).deposit]
  rw [fusion,intervalIntegral.integral_const_mul,b,p.initial.1,e,
    intervalIntegral.integral_sub i p.charge,intervalIntegral.integral_const_mul,
    p.transfer,l,p.initial.2.2,sub_zero,sub_zero]
  exact ⟨rfl,rfl⟩

/-- Conservative deposition subtracts all incident kinetic energy. -/
theorem gains (burn : 0.04091 < (x S).b) :
    13.08 < fusion x S / input x S ∧ 2.33 < netDeposit x S / input x S := by
  have h := p.bounds S (right_mem_Icc.mpr p.duration.1)
  have ip : 0 < input x S := by linarith [p.absorbed.1]
  rw [p.outputs.1,p.outputs.2,lt_div_iff₀ ip,lt_div_iff₀ ip]
  constructor <;> linarith [p.absorbed.2,h.fast.2,h.lost.2]

theorem gains_basic (burn : 0.0405 < (x S).b) :
    12.9 < fusion x S / input x S ∧ 2.1 < netDeposit x S / input x S := by
  have h := p.bounds S (right_mem_Icc.mpr p.duration.1)
  have ip : 0 < input x S := by linarith [p.absorbed.1]
  rw [p.outputs.1,p.outputs.2,lt_div_iff₀ ip,lt_div_iff₀ ip]
  constructor <;> linarith [p.absorbed.2,h.fast.2,h.lost.2]

end Pulse

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
