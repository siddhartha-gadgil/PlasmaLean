/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnRetainPulse

/-! # A lower bound on the required external cooling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
open MeasureTheory Set Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Bosch


variable {T q : ℝ} {hT : T ∈ Icc 15 15.01} {u v : ℝ → Space → ℝ} {x : ℝ → Stock}

namespace Pulse

theorem powers (cell : Pulse hT q u v x) :
    ContinuousOn (fun t => (x t).Y) I ∧ ContinuousOn (fun t => (x t).L) I := by
  have cy : ContinuousOn (fun t => (x t).Y) I :=
    (cell.depletion.continuous_spent (H:=daughter T) (alphaMean_measurable ..)
      (B:=3900) fun z => by
        have e := alphaMean_range D Tm T A N z
        rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [e.1] : 0 ≤ alphaMean D Tm T A N z)]
        exact e.2).congr cell.power
  have cl : ContinuousOn (fun t => (x t).L) I :=
    (cell.depletion.continuous_spent (B := 400)
      ((cell.launch.measurable.comp measurable_fst).add (cell.launch.measurable.comp measurable_snd))
      fun z => (norm_add_le _ _).trans
        (by simp only [Function.comp_apply]; linarith [cell.launch.bound z.1,cell.launch.bound z.2])).congr cell.cost
  exact ⟨cy,cl⟩

theorem radiation (cell : Pulse hT q u v x) : ContinuousOn (fun t => (x t).B) I := by
  have cu : ContinuousOn (fun t => (x t).u) I :=
    fun t ht => (cell.dynamics t ht).electrons.continuousAt.continuousWithinAt
  have cb : ContinuousOn (fun t => (x t).b) I :=
    fun t ht => (cell.dynamics t ht).burn.continuousAt.continuousWithinAt
  have cn : ContinuousOn (fun t => (x t).N) I :=
    continuousOn_const.congr cell.scale
  unfold Stock.B
  fun_prop

theorem totalCooling (cell : Pulse hT q u v x) :
    ContinuousOn (fun t => (x t).B + (x t).C) I :=
  (cell.powers.1.sub cell.powers.2).congr fun t ht => (cell.bounds t ht).switch.2

theorem controllerCooling (cell : Pulse hT q u v x) :
    ContinuousOn (fun t => (x t).C) I :=
  (cell.totalCooling.sub cell.radiation).congr fun t _ => by simp

/-- The charged energy sent out is bounded below independently of how
the slowing heat is divided between the thermal species. -/
theorem extracted (cell : Pulse hT q u v x) (heat : ℝ → ℝ)
    (balance : ∀ t ∈ I, heat t = (x t).Y - (x t).L) :
    159.65 < ∫ s in (0:ℝ)..10, heat s := by
  have pos : (0:ℝ) ≤ 10 := by norm_num
  have stop : (10:ℝ) ∈ I := ⟨pos,le_rfl⟩
  have a : IntervalIntegrable (fun t => (x t).Y) volume 0 10 :=
    cell.powers.1.intervalIntegrable_of_Icc pos
  have b : IntervalIntegrable (fun t => (x t).L) volume 0 10 :=
    cell.powers.2.intervalIntegrable_of_Icc pos
  have r : ContinuousOn (fun t => (x t).R) I :=
    cell.depletion.continuous_eventRate.congr cell.rate
  have ir := r.intervalIntegrable_of_Icc (μ := volume) pos
  have l := intervalIntegral.integral_mono_on pos (ir.const_mul 3540) a
    (fun t ht => (cell.bounds t ht).power.1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (cell.dynamics t (by rwa [uIcc_of_le pos] at ht)).burn) ir,cell.initial.1] at l
  have e : (∫ s in (0:ℝ)..10, heat s) = ∫ s in (0:ℝ)..10, ((x s).Y - (x s).L) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pos]
    exact balance
  rw [e,intervalIntegral.integral_sub a b,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => (cell.dynamics t (by rwa [uIcc_of_le pos] at ht)).fuel) b,cell.initial.2.2.2.2.1]
  linarith only [l,cell.burn,(cell.bounds 10 stop).lost.2]

/-- Per initial electron, even 16.2 keV of free-free radiation would
leave over 143.45 keV to be absorbed by the imposed cooling mechanism. -/
theorem cooling_required (cell : Pulse hT q u v x) :
    159.65 < (∫ t in (0:ℝ)..10, ((x t).B + (x t).C)) ∧
    (∫ t in (0:ℝ)..10, (x t).B) ≤ 16.2 ∧
    143.45 < (∫ t in (0:ℝ)..10, (x t).C) := by
  have pos : (0:ℝ) ≤ 10 := by norm_num
  have b := cell.radiation.intervalIntegrable_of_Icc (μ:=volume) pos
  have c := cell.controllerCooling.intervalIntegrable_of_Icc (μ:=volume) pos
  have upper : (∫ t in (0:ℝ)..10, (x t).B) ≤ 16.2 := by
    have a := intervalIntegral.integral_mono_on pos b (intervalIntegrable_const (c := (1.62:ℝ)))
      (fun t ht => (cell.bounds t ht).radiation.2.le)
    rw [intervalIntegral.integral_const,smul_eq_mul] at a
    linarith only [a]
  have lower := cell.extracted (fun t => (x t).B + (x t).C)
    (fun t ht => (cell.bounds t ht).switch.2)
  refine ⟨lower,upper,?_⟩
  rw [intervalIntegral.integral_add b c] at lower
  linarith only [lower,upper]

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Retain
