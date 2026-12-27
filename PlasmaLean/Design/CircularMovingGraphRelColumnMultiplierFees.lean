/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMotion

/-! # Paying for cutoff and time errors in the entropy inequality -/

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

theorem end_time {a χ g k b Φ d : ℝ} (a₀ : a ≤ 0) (h : χ ∈ Icc (0:ℝ) 1)
    (p : 0 ≤ k) (n : 0 ≤ b) (m : 0 ≤ d) (l : d ≤ Φ) (q : 3/4*b ≤ g) :
    a * χ * g * k * Φ + (-a) * (3/4) * (b*k*d) ≤
      (-a) * ((1-χ) * (b*k*d)) := by
  have h₀ := h.1
  have v := mul_le_mul_of_nonneg_left (mul_le_mul q l m (by linarith)) (show 0 ≤ -a*χ*k by
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr a₀) h₀) p)
  have u := mul_nonneg (mul_nonneg (neg_nonneg.mpr a₀)
    (sub_nonneg.mpr h.2)) (show 0 ≤ b*k*d by positivity)
  linear_combination v + u / 4

theorem edge {ψ χ' g k b Φ J : ℝ} (m : ψ ∈ Icc (0:ℝ) 1) (p : 0 ≤ k)
    (n : 0 ≤ g) (l : g ≤ 2*b) (o : 0 ≤ Φ)
    (h : |χ'| * b * k * Φ ≤ J) :
    ψ * χ' * g * k * Φ ≤ 2*J := by
  have e := (mul_le_mul_of_nonneg_left (le_abs_self χ') m.1).trans
    (mul_le_of_le_one_left (abs_nonneg _) m.2)
  have g₀ := mul_le_mul e l n (abs_nonneg _)
  calc
    _ ≤ |χ'| * (2*b) * k * Φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g₀ p) o
    _ = 2 * (|χ'| * b * k * Φ) := by ring
    _ ≤ _ := by gcongr

theorem volume_fee {H ψ χ g k b J : ℝ} (m : ψ ∈ Icc (0:ℝ) 1) (p : 0 ≤ k)
    (y : 0 ≤ χ) (n : 0 ≤ g) (l : g ≤ 2*b) (h : χ*b*k ≤ J) :
    H * (k * (ψ * χ * g)) ≤ 2 * |H| * J := by
  have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l y) p
  have v : k * (ψ * χ * g) ≤ 2*J := by
    calc
      _ ≤ k * (χ * g) := by gcongr; exact mul_le_of_le_one_left y m.2
      _ ≤ k * (χ * (2*b)) := f
      _ = 2 * (χ*b*k) := by ring
      _ ≤ _ := by gcongr
  have := m.1
  exact (mul_le_mul (le_abs_self H) v (by positivity) (abs_nonneg _)).trans_eq (by ring)

theorem source_fee {ψ χ g k b q : ℝ} (m : 0 ≤ ψ) (h : χ ∈ Icc (0:ℝ) 1)
    (n : 0 ≤ g) (l : g ≤ 2*b) (p : 0 ≤ k) (u : 0 ≤ q) :
    k * (ψ * χ * g) * q ≤ ψ * (2*(b*k*q)) := by
  have e := mul_le_mul (mul_le_of_le_one_right m h.2) l n m
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e p) u).trans_eq (by ring)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
