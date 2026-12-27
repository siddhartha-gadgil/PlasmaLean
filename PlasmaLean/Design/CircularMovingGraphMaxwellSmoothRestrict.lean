/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMatch
public import PlasmaLean.Design.CircularMovingGraphMaxwellGroupForcedCone
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Strong local convergence of physical smoothed sources and observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate ContDiff

namespace Kernel


open Metric
open scoped ENNReal


variable {a : Space} {R h : ℝ} {k : Kernel}

/-- A local physical current can be represented by any finite-energy extension
on a slightly larger ball. -/
private theorem local_average {J : Space → Fiber} {U V : State} (u : ∀ᵐ x,
    U x = ∫ y, k.f (x-y) • J y) (p : k.UnitAt h) (d : h ≤ 1)
    (e : ∀ᵐ x, x ∈ ball a (R+1) → J x = V x) :
    localization a R U = localization a R (k.blend V) := by
  apply Lp.ext
  filter_upwards [localized a R U,localized a R (k.blend V),
    u,k.blend_observe V] with x i j l b
  change localize a R U x = localize a R (k.blend V) x
  rw [i,j]
  by_cases m : x ∈ ball a R
  · rw [indicator_of_mem m,indicator_of_mem m,l,b,observe]
    apply integral_congr_ae
    filter_upwards [e] with y hi
    by_cases t : h ≤ ‖x-y‖
    · rw [p.radius _ t,zero_smul,zero_smul]
    have u : dist y x < h := by rw [dist_comm,dist_eq_norm]; exact lt_of_not_ge t
    exact congrArg (fun z => k.f (x-y) • z) (hi (mem_ball.mpr ((dist_triangle _ x _).trans_lt
      (by linarith [mem_ball.mp m]))))
  rw [indicator_of_notMem m,indicator_of_notMem m]

theorem local_source {J : Current} {V : State} (p : k.UnitAt h) (d : h ≤ 1)
    (e : ∀ᵐ x, x ∈ ball a (R+1) → J x = V x) :
    localization a R (k.source J) = localization a R (k.blend V) :=
  local_average (k.source_ae J) p d e

theorem local_blend {U V : State} (p : k.UnitAt h) (d : h ≤ 1)
    (e : ∀ᵐ x, x ∈ ball a (R+1) → U x = V x) :
    localization a R (k.blend U) = localization a R (k.blend V) :=
  local_average (k.blend_observe U) p d e

theorem local_id (a : Space) (R : ℝ) (U : State) : ∀ᵐ x, x ∈ ball a R →
    U x = localization a R U x := by
  filter_upwards [localized a R U] with x e m
  change U x = localize a R U x
  rw [e,indicator_of_mem m]

theorem local_nested (a : Space) (R : ℝ) (U : State) :
    localization a R (localization a (R+1) U) = localization a R U := by
  apply Lp.ext
  filter_upwards [localized a R (localization a (R+1) U),localized a R U,
    local_id a (R+1) U] with x i j k
  change localize a R (localization a (R+1) U) x = localize a R U x
  rw [i,j]
  by_cases m : x ∈ ball a R
  · rw [indicator_of_mem m,indicator_of_mem m]
    exact (k (ball_subset_ball (by linarith : R ≤ R+1) m)).symm
  rw [indicator_of_notMem m,indicator_of_notMem m]

theorem local_tendsto {ι : Type*} {l : Filter ι} {k : ι → Kernel} {h : ι → ℝ}
    {U : ι → State} {V : State}
    (p : ∀ i, (k i).UnitAt (h i)) (d : Tendsto h l (𝓝 0))
    (j : Tendsto (fun i => localization a (R+1) (U i)) l (𝓝 (localization a (R+1) V))) :
    Tendsto (fun i => localization a R ((k i).blend (U i))) l (𝓝 (localization a R V)) := by
  have w := (localization a R).continuous.continuousAt.tendsto.comp (blend_tendsto p d j)
  rw [local_nested] at w
  refine w.congr' ?_
  filter_upwards [d.eventually (gt_mem_nhds zero_lt_one)] with i e
  exact (local_blend (p i) e.le (local_id a (R+1) (U i))).symm

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
