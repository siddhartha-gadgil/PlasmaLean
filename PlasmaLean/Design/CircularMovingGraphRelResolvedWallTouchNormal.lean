/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchSymmetry

/-! # The signed detector sees a squared normal momentum -/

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

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

/-- Local squared normal momentum with a positive relativistic factor. -/
def amplitude (i : Fin 4) (r : ℝ) (p : Space) :=
  SI.light / 2 * profile i r p * (SI.light / Rel.Collision.H (SI.rest i) p)

theorem amplitude_nonneg (i : Fin 4) (p : Space) (e : 0 < r) :
    0 ≤ amplitude i r p := by
  have := (radial_bounds e p).1
  have := (radial_bounds (SI.rest_pos i) p).1
  have := H_pos (SI.rest_pos i) p
  have := light_pos
  rw [amplitude,profile,Pi.mul_apply]
  positivity

theorem work_eq (y : SI.System W) (i : Fin 4) (φ : Space → ℝ) (α r : ℝ)
    (hp : 0 < P) (h : ‖z.2.2‖ ≤ P) :
    work i φ (corrected y i φ α r P) z =
      α⁻¹ * (amplitude i r z.2.2 * (fderiv ℝ φ z.2.1 z.2.2)^2) := by
  change (φ z.2.1 + gain α * (weight i r P z.2.2 * ⟪z.2.2, direction φ z.2.1⟫) -
    φ z.2.1) * normal i φ z = _
  have e : SI.speed i z.2.2 = (SI.light * (Rel.Collision.H (SI.rest i) z.2.2)⁻¹) • z.2.2 :=
    smul_smul _ _ _
  rw [add_sub_cancel_left, normal,e,map_smul,smul_eq_mul,direction_value,amplitude,
    (weight_inside i r hp h).self_of_nhds,gain]
  ring

theorem H_ceiling {s M : ℝ} (k : 0 < s) (a : s ≤ M) (h : ‖p‖ ≤ P) :
    Rel.Collision.H s p ≤ M + P := by
  have e := H_pos k p
  have w : Rel.Collision.H s p ≤ s + ‖p‖ := by
    nlinarith only [H_sq s p,e,k,norm_nonneg p,mul_nonneg k.le (norm_nonneg p)]
  exact w.trans (add_le_add a h)

def floor (i : Fin 4) (P n : ℝ) :=
  SI.light / 2 * (n ^ 2 / (1 + P) * (n ^ 2 / (SI.rest i + P))) *
    (SI.light / (SI.rest i + P)) * (n / 2) ^ 2

theorem floor_positive (i : Fin 4) (hp : 0 < P) (q : 0 < n) : 0 < floor i P n := by
  have := light_pos
  have := SI.rest_pos i
  unfold floor
  positivity

theorem floor_le (i : Fin 4) {d : ℝ} (hp : 0 < P) (q : 0 < n)
    (l : 0 < r) (t : r ≤ 1) (a : n ≤ ‖p‖) (h : ‖p‖ ≤ P) (j : n / 2 ≤ |d|) :
    floor i P n ≤ amplitude i r p * d ^ 2 := by
  have := light_pos
  have u := SI.rest_pos i
  have v := H_pos l p
  have w := H_pos u p
  rw [floor,amplitude,profile,Pi.mul_apply,radial,radial,← sq_abs d]
  gcongr
  · exact H_ceiling l t h
  · exact H_ceiling u le_rfl h
  · exact H_ceiling u le_rfl h

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
