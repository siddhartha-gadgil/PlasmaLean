/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierTest

/-! # A one-point criterion for admissible paired weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

structure Localized (T η P L : ℝ) (v : ℝ → ℝ) (F : ℝ → Y → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  source : ∃ K : Set Y, IsCompact K ∧ ∀ t x, F t x ≠ 0 → x ∈ K
  low : ∀ t x, F t x ≠ 0 → 2*η < ‖x.2‖
  high : ∀ t x, F t x ≠ 0 → ‖x.2‖ ≤ P
  nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ F t x
  major : ∀ t ∈ Icc 0 T, ∀ x, F t x ≤ 2 * beta x.1 * v ‖x.2‖
  angle : ∀ t ∈ Icc 0 T, ∀ x i, |rotation i (F t) x| ≤ F t x*L*‖x.2‖^2
  terminal : ∀ x, F T x = 0

variable {T η P L : ℝ} {v : ℝ → ℝ} {F : ℝ → Y → ℝ}

theorem pair_support (p : 0 < η) {t : ℝ} {x : Y × Y} (h : pair η F t x ≠ 0) :
    ‖x.2-x.1‖ < η ∧ F t x.1 ≠ 0 ∧ |‖x.2.2‖ - ‖x.1.2‖| ≤ η := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  have k : ‖x.2-x.1‖ < η := by_contra fun l => a (productKernel_off p (le_of_not_gt l))
  exact ⟨k,b,(abs_norm_sub_norm_le _ _).trans ((norm_snd_le (x.2-x.1)).trans k.le)⟩

namespace Localized

variable (a : Localized T η P L v F)

include a

theorem band (p : 0 < η) (l : 0 ≤ L) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Band η P L (pair η F t) := by
  refine ⟨p,l,fun x => mul_nonneg (rectangle_nonneg p p _) (a.nonneg t ht _),
    ?_,fun x h => a.low _ _ (pair_support p h).2.1,
    fun x h => a.high _ _ (pair_support p h).2.1,fun x h => (pair_support p h).2.2⟩
  intro x j
  rw [pair_rotation η a.smooth,abs_mul,abs_of_nonneg (rectangle_nonneg p p _),
    pair,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using a.angle t ht x.1 j)
    (rectangle_nonneg p p _)

theorem dominated (p : 0 < η) : Absorption.Dominated T η v (pair η F) := by
  intro t ht x
  rw [pair,mul_comm]
  exact mul_le_mul_of_nonneg_right (a.major t ht x.1) (rectangle_nonneg p p _)

theorem admits (p : 0 < η) (l : 0 ≤ L) :
    ∃ S, Absorption.Test T η P L S (pair η F) (timePart (pair η F)) ∧
      Absorption.Dominated T η v (pair η F) := by
  obtain ⟨K,k,z⟩ := a.source
  refine ⟨cthickening η K,assemble (pair_smooth _ a.smooth) k.cthickening ?_
    (a.band p l) (fun x => by simp [pair,a.terminal]),a.dominated p⟩
  intro t x h
  obtain ⟨d,b,e⟩ := pair_support p h
  have s := a.low _ _ b
  have m := z t _ b
  refine ⟨⟨self_subset_cthickening _ m,mem_cthickening_of_dist_le _ _ _ _ m ?_⟩,
    le_min (by linarith) (by linarith [(abs_le.mp e).1])⟩
  rw [dist_eq_norm]
  exact d.le

end Localized

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
