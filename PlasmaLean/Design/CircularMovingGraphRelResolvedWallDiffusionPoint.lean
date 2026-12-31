/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallDiffusionCosts

/-! # A field-dependent majorant for the corrected drift -/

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

variable {d : ℝ} {S : Set Space}

/-- The true zero-momentum frequency is immaterial in the drift.
The spherical term acts on a multiple of the momentum there. -/
theorem at_zero (y : SI.System W) (i : Fin 4) (χ : Space → ℝ)
    (α r P : ℝ) (z : Kinetic.State) (h : z.2.2 = 0) :
    (corrected y i χ α r P).2.1 z = 0 := by
  change fderiv ℝ χ z.2.1 (SI.speed i z.2.2) + gain α *
    (Jet.product (frequency y i) (radialJet y i (weight i r P))
      (Orbit.Magnetic.moment y i (direction χ))).2.1 z = _
  simp [Jet.product, Jet.bracket, radialJet, Orbit.Magnetic.moment,
    h, SI.speed, Capped.speedField, weight, profile, radial]

def remainder (i : Fin 4) (d : ℝ) := SI.light / SI.rest i * (firstPrice / d)

theorem remainder_nonneg (i : Fin 4) (hd : 0 < d) : 0 ≤ remainder i d :=
  mul_nonneg (div_nonneg light_pos.le (SI.rest_pos i).le) (first_nonneg hd)

theorem majorant (g : Localized χ S d) (s : ContDiff ℝ ∞ χ)
    (a : Rate y i α) (hd : 0 < d) (ha : 0 < α) (hp : 0 < P) (hr : 0 < r)
    (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    |(corrected y i χ α r P).2.1 z| ≤
      r * remainder i d + gain α * (streaming P d + forcing P d * ‖lorentz y i z‖) := by
  have l := gain_pos ha
  by_cases k : z.2.2 = 0
  · rw [at_zero y i χ α r P z k, abs_zero]
    have := remainder_nonneg i hd
    have := streaming_nonneg hp d
    have := forcing_nonneg P hd
    positivity
  refine (drift_bound y i s ha hr hp z h (a _ k)).trans ?_
  unfold remainder streaming forcing
  have := light_pos
  have := SI.rest_pos i
  rw [← mul_assoc r]
  have b := g.grad z.2.1
  have c := g.hess z.2.1
  gcongr

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
