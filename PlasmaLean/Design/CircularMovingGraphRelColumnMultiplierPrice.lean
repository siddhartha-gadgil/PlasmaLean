/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierIntegrate

/-! # Recovering the individual variation estimate at fixed scales -/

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

def price (T N B R I C D H : ℝ) :=
  2*(R+I+T*(N*B)+N*C+(2+2 * |H|)*D + N*B + 2)

theorem price_pos {T N B R I C D : ℝ} (t : 0 ≤ T) (n : 0 ≤ N)
    (b : 0 ≤ B) (o : 0 ≤ R) (u : 0 ≤ I) (c : 0 ≤ C) (d : 0 ≤ D) (H : ℝ) :
    0 ≤ price T N B R I C D H := by
  unfold price
  positivity

theorem cover {T N B R I C D H f Λ a j s g q : ℝ}
    (t : 0 ≤ T) (n : 0 ≤ N) (b : 0 ≤ B) (o : 0 ≤ R) (u : 0 ≤ I)
    (c : 0 ≤ C) (d : 0 ≤ D) (l : 1 ≤ Λ) (x : 0 ≤ g) (y : 0 ≤ q)
    (k : 0 ≤ f + I*Λ)
    (i : f + (3/4) * a ≤ R + T*(N*B*Λ) + N*B*g + 2*q + N*s + (2+2 * |H|)*j)
    (m : s ≤ C*Λ) (w : j ≤ D*Λ) :
    a ≤ price T N B R I C D H * Λ + price T N B R I C D H * (g+q) := by
  let p := R+I+T*(N*B)+N*C+(2+2 * |H|)*D
  have h : (3/4) * a ≤ p * Λ + N*B*g + 2*q := by
    unfold p
    linear_combination i + k + le_mul_of_one_le_right o l + mul_le_mul_of_nonneg_left m n +
      mul_le_mul_of_nonneg_left w (show 0 ≤ 2+2 * |H| by positivity)
  have r : 0 ≤ p := by unfold p; positivity
  let Y := price T N B R I C D H
  have z : Y = 2*(p + N*B + 2) := rfl
  have v : 0 ≤ N*B := mul_nonneg n b
  have e : p * Λ ≤ 3/4*Y*Λ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have m₁ : N*B*g ≤ 3/4*Y*g := mul_le_mul_of_nonneg_right (by linarith) x
  have m₂ : 2*q ≤ 3/4*Y*q := mul_le_mul_of_nonneg_right (by linarith) y
  change a ≤ Y * Λ + Y * (g+q)
  linarith only [e,m₁,m₂,h]

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

variable {ε B F H₀ : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J : ℝ → Y × Y → ℝ}

variable {W : ℝ → Y × Y → ℝ} {S : Set Y} {N R I D₀ : ℝ}

theorem pair_sum (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (m : Terminal T ψ) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
    (w : Variation.Weight ε v) :
    let g := fun t => ψ t * Variation.A η v (speciesPhase r i t)
    let s := fun t => ψ t * Variation.A η v (slice (Q i) t)
    (0 ≤ ∫ t in Ioc 0 T, g t) ∧ (0 ≤ ∫ t in Ioc 0 T, s t) ∧
    (∫ t in Ioc 0 T, ψ t * (Variation.A η v (speciesPhase r i t) +
      Variation.A η v (slice (Q i) t))) =
      (∫ t in Ioc 0 T, g t) + ∫ t in Ioc 0 T, s t := by
  obtain ⟨a,b⟩ := observed_int r i src w p q l
  unfold JointInt at a b
  have o (f : ℝ → Y → ℝ) : 0 ≤ ∫ t in Ioc 0 T, ψ t * Variation.A η v (f t) :=
    integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      mul_nonneg (m.range _ (Ioc_subset_Icc_self ht)).1 (Variation.A_nonneg w p _))
  refine ⟨o _,o _,?_⟩
  simp_rw [mul_add]
  exact integral_add (time_mul m.smooth.continuous a.integral_prod_left)
    (time_mul m.smooth.continuous b.integral_prod_left)

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
