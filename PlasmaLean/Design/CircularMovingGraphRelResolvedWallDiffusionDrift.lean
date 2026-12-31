/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionCancellation

/-! # Expansion of the corrected drift on the occupied region -/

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

def error (i : Fin 4) (r : ℝ) (χ : Space → ℝ) (x p v : Space) : ℝ :=
  profile i r p * ⟪p, fderiv ℝ (direction χ) x (SI.speed i p)⟫ +
    (profile i r p * ⟪v, direction χ x⟫ +
      ⟪p, direction χ x⟫ * fderiv ℝ (profile i r) p v)

/-- An exact identity on the occupied support. The auxiliary momentum
cutoff does not enter any derivative here. -/
theorem drift_eq (y : SI.System W) (i : Fin 4) (χ : Space → ℝ)
    (α r : ℝ) (hp : 0 < P) (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P)
    (nu : y.ν i ‖z.2.2‖ = α / ‖z.2.2‖ ^ 3) :
    (corrected y i χ α r P).2.1 z =
      (fderiv ℝ χ z.2.1 (SI.speed i z.2.2) -
        gain α * profile i r z.2.2 * (2 * (α / ‖z.2.2‖ ^ 3)) *
          ⟪z.2.2, direction χ z.2.1⟫) +
      gain α * error i r χ z.2.1 z.2.2 (lorentz y i z) := by
  have eq := weight_inside i r hp h
  change fderiv ℝ χ z.2.1 (SI.speed i z.2.2) + gain α *
    (Jet.product (frequency y i) (radialJet y i (weight i r P))
      (Orbit.Magnetic.moment y i (direction χ))).2.1 z = _
  simp only [Jet.product, Jet.bracket, radialJet,
    Orbit.Magnetic.moment, angularDrift, frequency, nu, inner_sub_left, real_inner_smul_left,
    eq.self_of_nhds, eq.fderiv_eq (𝕜 := ℝ), Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    mul_zero, error]
  ring

theorem value_bound (y : SI.System W) (i : Fin 4) (χ : Space → ℝ)
    (hr : 0 < r) (ha : 0 < α) (hp : 0 < P) (z : Kinetic.State) :
    |(corrected y i χ α r P).1 z - χ z.2.1| ≤
      gain α * ((2 * P) ^ 3 * ‖fderiv ℝ χ z.2.1‖) := by
  change |χ z.2.1 + gain α * (weight i r P z.2.2 * ⟪z.2.2, direction χ z.2.1⟫) -
    χ z.2.1| ≤ _
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (gain_pos ha), abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (gain_pos ha).le
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans ?_
  rw [← mul_assoc, direction_norm]
  exact mul_le_mul_of_nonneg_right (weight_bound i hr hp _) (norm_nonneg _)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
