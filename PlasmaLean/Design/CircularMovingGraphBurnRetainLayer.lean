/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainElectron

public import PlasmaLean.Design.CircularMovingGraphBurnContractPulse

/-! # Reference layer for the retained-helium contract -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch

open PlasmaLean.Contract
open Operating hiding Layer I
open scoped NNReal

structure Layer (T : ℝ) (hT : T ∈ Icc 15 15.01) (q : ℝ) where
  u : ℝ → Space → ℝ
  v : ℝ → Space → ℝ
  x : ℝ → Stock
  cell : Pulse hT q u v x

variable {T : ℝ} {hT : T ∈ Icc 15 15.01} {q t : ℝ}

namespace Layer
variable (a : Layer T hT q)

def temp : PulseSpecies → ℝ → ℝ
  | .deuterium => fun t => 2/3*((∫ z, capped T z*a.u t z ∂law hT)/(∫ z, a.u t z ∂law hT))
  | .tritium => fun t => 2/3*((∫ z, capped T z*a.v t z ∂law hT)/(∫ z, a.v t z ∂law hT))
  | .electron => fun t => 2*(a.x t).u/3

def count (i : PulseSpecies) (t : ℝ) := match i with
  | .electron => 1
  | _ => (a.x t).fuel

theorem charge_le (i : PulseSpecies) (ht : t ∈ I) : charge i ≤ a.count i t := by
  cases i <;> norm_num [count,charge,Stock.fuel] <;> linarith [(a.cell.bounds t ht).burn]

private theorem ion_high {w y : ℝ → Space → ℝ} {g : Space × Space → ℝ}
    (d : Depletion (law hT) (law hT) q 10 g w y) (f : Launch (law hT) (capped T))
    (ht : t ∈ I) (lo : 0.8645 < ∫ z, w t z ∂law hT) :
    2/3 * ((∫ z, capped T z * w t z ∂law hT) / (∫ z, w t z ∂law hT)) ≤ 18 := by
  have h : (∫ z, capped T z * w t z ∂law hT) ≤ 22.5 :=
    (integral_mono_of_nonneg (ae_of_all _ fun z =>
      mul_nonneg (f.window z).1 ((d.du t ht).2 z)) f.integrable (ae_of_all _ fun z =>
        mul_le_of_le_one_right (f.window z).1 (d.upper ht z))).trans_eq f.mean
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < ∫ z, w t z ∂law hT)]
  linarith

theorem temp_range (i : PulseSpecies) (ht : t ∈ I) : a.temp i t ∈ Icc 10 22 := by
  obtain ⟨d,w,l,u⟩ := a.cell.temps t ht
  have p : 0.8645 < 2*(a.x t).fuel := by unfold Stock.fuel; linarith [(a.cell.bounds t ht).burn]
  obtain ⟨x,y⟩ := a.cell.counts t ht
  cases i
  · unfold temp
    constructor <;> linarith [ion_high a.cell.depletion a.cell.launch ht (p.trans_eq x.symm)]
  · unfold temp
    constructor <;> linarith [ion_high a.cell.depletion.flip a.cell.launch ht (p.trans_eq y.symm)]
  · unfold temp
    constructor <;> linarith

theorem release_cont : ContinuousOn (fun s => (a.x s).R) I :=
  a.cell.depletion.continuous_eventRate.congr a.cell.rate

theorem rad_cont : ContinuousOn (fun s => (a.x s).B) I :=
  a.cell.radiation

theorem loss_cont : ContinuousOn (fun s => (a.x s).L+(a.x s).C) I :=
  a.cell.powers.2.add a.cell.controllerCooling

def release : PulseRate 10 := ⟨fun s => 17589*(a.x s).R,
  (a.release_cont.intervalIntegrable_of_Icc (by norm_num)).const_mul _⟩
def dep : PulseRate 10 := ⟨fun s => 4*(a.x s).WF, by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  exact fun s hs => ((a.cell.dynamics s hs).stock.const_mul 4).continuousAt.continuousWithinAt⟩
def rad : PulseRate 10 := ⟨_,a.rad_cont.intervalIntegrable_of_Icc (by norm_num)⟩
def remLoss : PulseRate 10 := ⟨_,a.loss_cont.intervalIntegrable_of_Icc (by norm_num)⟩

theorem fusion_total (ht : t ∈ I) : a.release.total t = 17589*(a.x t).b := by
  change (∫ s in (0:ℝ)..t, 17589*(a.x s).R) = _
  rw [intervalIntegral.integral_const_mul]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => (a.cell.dynamics r (Icc_subset_Icc_right ht.2
      (by rwa [uIcc_of_le ht.1] at hr))).burn)
    ((a.release_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
      (μ:=volume) ht.1)
  rw [e,a.cell.initial.1,sub_zero]

theorem heat (ht : t ∈ I) : (a.x t).thermal - (a.x 0).thermal =
    a.dep.total t - a.rad.total t - a.remLoss.total t := by
  have i := a.dep.intervalIntegrable_prefix ht
  have j := a.rad.intervalIntegrable_prefix ht
  have k := a.remLoss.intervalIntegrable_prefix ht
  unfold PulseRate.total
  erw [← intervalIntegral.integral_sub i j, ← intervalIntegral.integral_sub (i.sub j) k]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((i.sub j).sub k)
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  convert (a.cell.dynamics s (Icc_subset_Icc_right ht.2 hs)).thermal using 1
  simp only [dep,rad,remLoss]
  ring
end Layer
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
