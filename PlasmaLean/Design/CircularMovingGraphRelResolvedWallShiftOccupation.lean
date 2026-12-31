/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftRate

/-! # Occupied radial moments of a thermal path law -/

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

theorem diffusivity_continuous (i : Fin 4) : Continuous (diffusivity i) := by
  have a : Continuous (Rel.Collision.H (SI.rest i)) :=
    (Capped.shell_smooth (SI.rest_pos i)).continuous
  have b : ∀ p, Rel.Collision.H (SI.rest i) p ≠ 0 := fun _ => (H_pos (SI.rest_pos i) _).ne'
  unfold diffusivity
  simp only [speed_norm]
  exact (continuous_id.norm.pow 3).mul
    (((continuous_const.mul (a.inv₀ b)).mul continuous_id.norm).pow 2)

theorem diffusivity_int (o : Cuts.Regular D) (h : Support D y i P) :
    Integrable (fun z => diffusivity i z.2.2) (occupied D y i 0 10) := by
  have := occupied_finite o y i 0 10
  refine (integrable_const (P ^ 3 * SI.light ^ 2)).mono'
    ((diffusivity_continuous i).comp continuous_snd.snd).aestronglyMeasurable ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (diffusivity_nonneg ..)]
  refine (diffusivity_bound ..).trans ?_
  gcongr

theorem occupation_mass (o : Cuts.Regular D) (q : Process D y i Q) :
    (occupied D y i 0 10).real univ ≤ Q.real univ * 10 := by
  have := q.finite
  have := occupied_finite o y i 0 10
  have m := q.mean (g := fun _ => (1:ℝ)) o measurable_const (integrable_const _)
  rw [integral_const, smul_eq_mul, mul_one] at m
  rw [← m, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
  · filter_upwards with z
    exact integral_nonneg (fun _ => zero_le_one)
  filter_upwards [q.support] with z hz
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact (measureReal_mono hz).trans_eq (by norm_num [Real.volume_real_Ioc])

theorem diffusivity_le (o : Cuts.Regular D) (q : Process D y i Q)
    (hp : 0 < P) (h : Support D y i P) :
    (∫ z, diffusivity i z.2.2 ∂occupied D y i 0 10) ≤
      Q.real univ * 10 * (P ^ 3 * SI.light ^ 2) := by
  have := occupied_finite o y i 0 10
  refine (integral_mono_ae (diffusivity_int o h)
    (integrable_const (P ^ 3 * SI.light ^ 2)) ?_).trans ?_
  · filter_upwards [h] with z hz
    refine (diffusivity_bound ..).trans ?_
    gcongr
  rw [integral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (occupation_mass o q) (by positivity)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
