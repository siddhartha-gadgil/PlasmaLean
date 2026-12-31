/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpGradient

/-! # Scattering threshold affine in the requested exponential decay -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth
variable {d l : ℝ} {S : Set Space}


/-- Cost of the derivative square from the exponential chain rule. -/
def varianceCost (P d : ℝ) := P ^ 3 * SI.light * (firstPrice / d) ^ 2

def growth (i : Fin 4) (P d M l : ℝ) :=
  remainder i d + streaming P d + l * varianceCost P d + forcing P d * M

/-- Sufficient SI coefficient in the inverse-cube rate. Here M bounds
the Lorentz force, P bounds momentum and d is a distance in metres. -/
def expPrice (i : Fin 4) (P d M l : ℝ) :=
  SI.light * (1 + l * endpoint P d + 40 * growth i P d M l)

theorem growth_nonneg (i : Fin 4) (hp : 0 < P) (hd : 0 < d) (hm : 0 ≤ M)
    (hl : 0 ≤ l) : 0 ≤ growth i P d M l := by
  have := remainder_nonneg i hd
  have := streaming_nonneg hp d
  have := forcing_nonneg P hd
  have := light_pos
  unfold growth varianceCost
  positivity

theorem expPrice_pos (i : Fin 4) (hp : 0 < P) (hd : 0 < d) (hm : 0 ≤ M)
    (hl : 0 ≤ l) : 0 < expPrice i P d M l := by
  have := growth_nonneg i hp hd hm hl
  have := endpoint_nonneg hp hd
  have := light_pos
  unfold expPrice
  positivity

theorem expPrice_bounds (hp : 0 < P) (hd : 0 < d) (hm : 0 ≤ M)
    (hl : 0 ≤ l) (t : expPrice i P d M l ≤ α) :
    0 < α ∧ gain α * (l * endpoint P d) ≤ 1 / 2 ∧ gain α * growth i P d M l ≤ 1 / 80 := by
  have a := (expPrice_pos i hp hd hm hl).trans_le t
  have b := growth_nonneg i hp hd hm hl
  have c := endpoint_nonneg hp hd
  have u := light_pos
  unfold expPrice at t
  refine ⟨a, ?_, ?_⟩ <;> rw [gain, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  · linarith only [t, u, mul_nonneg u.le b]
  · linarith only [t, u, mul_nonneg (mul_nonneg u.le hl) c]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
