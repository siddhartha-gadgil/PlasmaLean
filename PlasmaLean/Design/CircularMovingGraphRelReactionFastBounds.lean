/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionFastControl

/-! # Controller power bounds independent of the electron window and phase ceiling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer

open Fields Real MeasureTheory Set Filter Topology Metric Mild Flight.Species
open Kernel.Local.Reaction (Parameters species_ae events lossU birthU birthK)
open scoped ENNReal NNReal

namespace Window

open Kernel.Local.Reaction (pressure_margin events_bound)

variable (w : Window) (b : Calibrated) (P : Parameters)

/-- Nonnegative preactivation birth pressure surplus with an upper bound
depending only on the fixed incident fuel cap and the physical kernel. -/
theorem reaction_surplus (P : Parameters) (u : Cell) :
    birthU P u - lossU P u ∈ Icc 0 (3900*P.rate) := by
  obtain ⟨_,a,d⟩ := pressure_margin P u
  obtain ⟨p,r⟩ := events_bound P u
  exact ⟨by linarith only [p,a],by linarith only [r,d]⟩

/-- The pressure released by slowing covers the pressure needed for the
slow helium resets even on an arbitrary clipped fiber. -/
theorem transfer_surplus (h : w.AlphaBand) (u : Cell) :
    w.PU u - b.ash.pressure * w.J u ∈ Icc 0 105000 := by
  obtain ⟨d,j,k⟩ := w.transfer_bounds h u
  have n := w.J_bound u
  have a := b.helium.2.2
  have l := mul_le_mul_of_nonneg_right a.2 n.1
  exact ⟨by linarith only [l,j.1,d.1,n.1],
    by linarith only [j.2,k.2,mul_nonneg a.1 n.1]⟩

/-- Explicit signed bounds for the requested electron pressure rate. -/
theorem GU_bound (h : w.AlphaBand) (u : Cell) :
    w.GU b P u ∈ Icc (-3900 * P.rate) 105000 := by
  have a := reaction_surplus P u
  have t := w.transfer_surplus b h u
  unfold GU
  exact ⟨by linarith only [a.2,t.1],by linarith only [a.1,t.2]⟩

/-- The signed transfer correction is small relative to the absolute
power cap because kinetic energy and pressure track each other. -/
theorem transfer_correction (h : w.AlphaBand) (u : Cell) :
    w.Ptr u - (b.high.energy-b.low.energy)/18 * w.PU u ∈ Icc (-9450:ℝ) 105 := by
  obtain ⟨_,j,k⟩ := w.transfer_bounds h u
  have q : 0 ≤ w.PU u := by linarith only [j.1,k.1]
  have l := mul_le_mul_of_nonneg_right b.slope.1.le q
  have r := mul_le_mul_of_nonneg_right b.slope.2.le q
  exact ⟨by linarith only [j.2,k.2,r],by linarith only [k.2,j.1,l]⟩

/-- The cost of the slow reset accounts for the difference between its
kinetic and pressure observables. -/
theorem ash_correction (u : Cell) :
    ((b.high.energy-b.low.energy)/18*b.ash.pressure - 22.5) * w.J u ∈
      Icc (-337.5:ℝ) 30.375 := by
  have j := w.J_bound u
  obtain ⟨a,k⟩ := b.helium.2.2
  have s := b.slope
  have r : 0 ≤ (b.high.energy-b.low.energy)/18 := zero_le_one.trans s.1.le
  have n := mul_nonneg r a
  have l := mul_le_mul s.2.le k a (by norm_num : (0:ℝ) ≤ 1.09)
  have v := mul_nonneg n j.1
  have t := mul_le_mul_of_nonneg_right l j.1
  exact ⟨by linarith only [v,j.2],by linarith only [t,j.2]⟩

/-- Exact decomposition used in the pressure switch estimate. -/
theorem Pc_split (u : Cell) :
    w.Pc b P u =
      (b.high.energy-b.low.energy)/18 * (birthU P u - lossU P u) +
      (w.Ptr u - (b.high.energy-b.low.energy)/18 * w.PU u) +
      ((b.high.energy-b.low.energy)/18 * b.ash.pressure - 22.5) * w.J u := by
  unfold Pc De GU
  ring

/-- Uniform explicit bound independent of the ambient density cap, electron
cutoff and time. Only the fixed reaction-rate ceiling enters. -/
theorem Pc_bound (h : w.AlphaBand) (u : Cell) :
    w.Pc b P u ∈ Icc (-9787.5:ℝ) (4251 * P.rate + 135.375) := by
  have a := w.ash_correction b u
  have d := w.transfer_correction b h u
  have k := reaction_surplus P u
  have l := mul_nonneg (zero_le_one.trans b.slope.1.le) k.1
  have r := mul_le_mul b.slope.2.le k.2 k.1 (by norm_num : (0:ℝ) ≤ 1.09)
  rw [Pc_split]
  exact ⟨by linarith only [a.1,d.1,l],by linarith only [a.2,d.2,r]⟩

/-- A nonnegative cooling output cannot exceed the positive controller cap
when it applies the stipulated switch after subtracting radiation. -/
theorem switched_Pc_bound (h : w.AlphaBand) (u : Cell) {B : ℝ} (q : 0 ≤ B) :
    (w.Pc b P u - B) * smoothTransition (w.Pc b P u - B) ∈
      Icc 0 (4251 * P.rate + 135.375) := by
  by_cases l : w.Pc b P u - B ≤ 0
  · rw [smoothTransition.zero_of_nonpos l,mul_zero]
    have a := P.nonneg.2.2.2
    exact ⟨le_rfl,by positivity⟩
  have m := le_of_not_ge l
  exact ⟨mul_nonneg m (smoothTransition.nonneg _),
    (mul_le_of_le_one_right m (smoothTransition.le_one _)).trans
      ((sub_le_self _ q).trans (w.Pc_bound b P h u).2)⟩

end Window

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
