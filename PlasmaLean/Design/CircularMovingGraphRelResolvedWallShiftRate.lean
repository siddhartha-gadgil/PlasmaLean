/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftMoment

/-! # Identification of the variance rate with a radial velocity moment -/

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

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

theorem speed_norm (i : Fin 4) (p : Space) :
    ‖SI.speed i p‖ = SI.light * (H (SI.rest i) p)⁻¹ * ‖p‖ := by
  have hp := SI.rest_pos i
  have sp : SI.speed i p = (SI.light * (H (SI.rest i) p)⁻¹) • p := smul_smul _ _ _
  rw [sp, norm_smul, Real.norm_of_nonneg (mul_nonneg light_pos.le
    (inv_pos.mpr (H_pos hp p)).le)]

theorem covTrace_identity (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (hr : 0 < r) (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    α * covTrace y i α r P z = (‖z.2.2‖ / H r z.2.2) ^ 2 * diffusivity i z.2.2 := by
  rw [covTrace_eq, (weight_inside i r hp h).self_of_nhds, diffusivity, speed_norm]
  by_cases e : z.2.2 = 0
  · simp [e]
  rw [frequency, a _ e, gain, profile, Pi.mul_apply, radial, radial]
  have h₀ := norm_ne_zero_iff.mpr e
  have h₁ := H_pos hr z.2.2
  have h₂ := H_pos (SI.rest_pos i) z.2.2
  field_simp
  ring

theorem covTrace_close (a : Rate y i α) (ha : 0 < α) (hp : 0 < P)
    (hr : 0 < r) (z : Kinetic.State) (h : ‖z.2.2‖ ≤ P) :
    |α * covTrace y i α r P z - diffusivity i z.2.2| ≤
      2 * r * P ^ 2 * SI.light ^ 2 := by
  let v := ‖z.2.2‖ / H r z.2.2
  have x : 0 ≤ v := div_nonneg (norm_nonneg _) (H_pos hr _).le
  obtain ⟨b,k⟩ := residual hr z.2.2
  change 0 ≤ 1 - v at b
  have e := sub_nonneg.mp b
  have w : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr (pow_le_one₀ x e)
  have j : 1 - v ^ 2 ≤ 2 * (1 - v) := by nlinarith [sq_nonneg (1 - v)]
  rw [covTrace_identity a ha hp hr z h, abs_sub_comm, ← one_sub_mul, abs_mul,
    abs_of_nonneg w, abs_of_nonneg (diffusivity_nonneg ..)]
  refine (mul_le_mul j (diffusivity_bound i _) (diffusivity_nonneg ..)
    (mul_nonneg two_pos.le b)).trans ?_
  rw [show 2 * (1 - v) * (‖z.2.2‖ ^ 3 * SI.light ^ 2) =
      2 * ((1 - v) * ‖z.2.2‖) * ‖z.2.2‖ ^ 2 * SI.light ^ 2 by ring]
  gcongr

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
