/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftVariance

/-! # Scaled variance of the compensated motion -/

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

/-- Only the test uses regularization. The frequency is singular at zero. -/
theorem tracer_error (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P) (hr : 0 < r) (h : Support D y i P) :
    |α * (∫ z, jumpTrace y i α r P z ∂Q) -
        (∫ z, diffusivity i z.2.2 ∂occupied D y i 0 10)| ≤
      Q.real univ * 10 * (2 * r * P ^ 2 * SI.light ^ 2) := by
  have := occupied_finite o y i 0 10
  rw [variance_trace o q α hr P, ← integral_const_mul,
    ← integral_sub ((covTrace_int q α hr P).const_mul α) (diffusivity_int o h),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae
    (((covTrace_int q α hr P).const_mul α).sub (diffusivity_int o h)).norm
    (integrable_const (2 * r * P ^ 2 * SI.light ^ 2)) ?_).trans ?_
  · filter_upwards [h] with z hz
    exact covTrace_close a ha hp hr z hz
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (occupation_mass o q.toProcess) (by positivity)

theorem tracer_upper (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P) (hr : 0 < r) (h : Support D y i P) :
    α * (∫ z, jumpTrace y i α r P z ∂Q) ≤ Q.real univ * 10 * (P ^ 3 * SI.light ^ 2) := by
  rw [variance_trace o q α hr P, ← integral_const_mul]
  refine le_trans ?_ (diffusivity_le o q.toProcess hp h)
  refine integral_mono_ae ((covTrace_int q α hr P).const_mul α) (diffusivity_int o h) ?_
  filter_upwards [h] with z hz
  rw [covTrace_identity a ha hp hr z hz]
  have e := H_pos hr z.2.2
  exact mul_le_of_le_one_left (diffusivity_nonneg ..) (pow_le_one₀
    (div_nonneg (norm_nonneg _) e.le) ((div_le_one e).mpr (timelike hr _).le))

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
