/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierFees

/-! # Pointwise assembly of the adjoint estimate -/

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

theorem expansion_bound {ψ a χ χ' g g' k k' b d q Φ J H u v C : ℝ}
    (m : ψ ∈ Icc (0:ℝ) 1) (a₀ : a ≤ 0) (x : χ ∈ Icc (0:ℝ) 1)
    (n : 0 ≤ g) (l : g ≤ 2*b) (w : 3/4*b ≤ g)
    (p : 0 ≤ k) (b₀ : 0 ≤ b) (d₀ : 0 ≤ d) (q₀ : 0 ≤ q) (j : d ≤ Φ)
    (h : |χ'| * b * k * Φ ≤ J) (r : χ*b*k ≤ J)
    (s : 0 ≤ C*v) (t : χ * (g' * k + g * k') * Φ ≤ C * (u+v)) :
    expansion ψ a k k' χ χ' g g' * Φ + k * (ψ * χ * g) * q +
      H * (k * (ψ * χ * g)) + (-a) * (3/4) * (b*k*d) ≤
      (-a) * ((1-χ) * (b*k*d)) + ψ * (C*u + 2*(b*k*q)) +
      C*v + (2 + 2 * |H|) * J := by
  unfold expansion
  have y := end_time a₀ x p b₀ d₀ j w
  have z := edge m p n l (d₀.trans j) h
  have f := volume_fee (H:=H) m p x.1 n l r
  have e := source_fee m.1 x n l p q₀
  have d := mul_le_of_le_one_left s m.2
  linear_combination y + z + f + e + d + mul_le_mul_of_nonneg_left t m.1

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
