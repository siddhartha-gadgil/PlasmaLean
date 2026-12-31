/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchBend

/-! # Uniform bounds for a smooth one-sided detector -/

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

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

theorem bend_slope : ContDiff ℝ ∞ (deriv bend) :=
  (contDiff_infty_iff_deriv.mp bend_smooth).2

theorem bend_convex {s : ℝ} (h : s ≤ 0) :
    0 ≤ deriv (deriv bend) s := by
  rcases lt_trichotomy s (-(1 / 4)) with a|e|a
  · exact (bend_off a).2.2.ge
  · rw [bend_second (abs_lt.mpr ⟨by linarith,by linarith⟩), e]
    norm_num
  exact (positive_curvature a (h.trans (by norm_num))).le

theorem bend_floor : ∃ c > (0 : ℝ), ∀ s : ℝ, |s| ≤ 1 / 8 → c ≤ deriv (deriv bend) s := by
  obtain ⟨s,h,m⟩ := (isCompact_Icc (a := -(1 / 8:ℝ)) (b := 1 / 8)).exists_isMinOn
    (nonempty_Icc.mpr (by norm_num)) (bend_slope.continuous_deriv (by simp)).continuousOn
  exact ⟨_,positive_curvature (by linarith only [h.1]) h.2,fun _ b => m (abs_le.mp b)⟩

structure Curvature (C R : ℝ) : Prop where
  positive : 0 < R
  cap : 1 ≤ C
  val : ∀ s, |bend s| ≤ C
  first : ∀ s, |deriv bend s| ≤ C
  second : ∀ s, |deriv (deriv bend) s| ≤ C
  gain : ∀ s, |s| ≤ 1 / 8 → R ≤ deriv (deriv bend) s

theorem curvature : ∃ C R : ℝ, Curvature C R := by
  obtain ⟨a,b⟩ := bend_compact.exists_bound_of_continuous bend_smooth.continuous
  obtain ⟨c,d⟩ := bend_compact.deriv.exists_bound_of_continuous bend_slope.continuous
  obtain ⟨e,f⟩ := bend_compact.deriv.deriv.exists_bound_of_continuous
    (bend_slope.continuous_deriv (by simp))
  obtain ⟨r,p,q⟩ := bend_floor
  refine ⟨max (max a c) (max e 1),r,p,(le_max_right ..).trans (le_max_right ..),?_,?_,?_,q⟩
  · exact fun s => (b s).trans ((le_max_left ..).trans (le_max_left ..))
  · exact fun s => (d s).trans ((le_max_right ..).trans (le_max_left ..))
  exact fun s => (f s).trans ((le_max_left ..).trans (le_max_right ..))

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
