/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointSolution
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFields

/-! # A shifted electric launch bound after localization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D K M P Z : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {v₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {Y : Screen} {l r : Seed (charges e)}


variable {k : MaxwellGroup.Kernel} {W h : ℝ} {b : Space}

/-- The truncation at large distance does not change the centering
identity anywhere reachable during the observation interval. -/
theorem profile_offset (v : MemLp (traceField axis W H) 2 volume)
    (u : k.UnitAt h) (bd : ∀ z, ‖H z - b‖ ≤ K) {x : ℝ} (hx : |x|+h ≤ W) :
    ‖profile k (RelBackground.coilState v) x - b‖ ≤ K := by
  have m : (∫ y, k.f (x • axis-y)) = 1 := (integral_sub_left_eq_self _ _ _).trans u.mass
  have j : Integrable (fun y => k.f (x • axis-y)) :=
    Integrable.of_integral_ne_zero (m.symm ▸ one_ne_zero)
  have i : Integrable (fun y => k.f (x • axis-y) • traceField axis W H y) := by
    apply (readB.integrable_comp (k.observe_int (RelBackground.coilState v) (x • axis))).congr
    filter_upwards [RelBackground.coil_ae v] with y eq
    rw [map_smul,eq,RelBackground.read_magnetic]
  rw [profile,← RelBackground.incident_eq v k 0,RelBackground.incident_convolution]
  have e : (∫ y, k.f (x • axis-y) • b) = b := by
    rw [integral_smul_const,m,one_smul]
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← integral_sub i (j.smul_const b)]
  refine (norm_integral_le_of_norm_le (j.mul_const K) ?_).trans_eq ?_
  · filter_upwards with y
    by_cases a : h ≤ ‖x • axis-y‖
    · simp [u.radius _ a]
    have c : y ∈ closedBall (0:Space) W := by
      apply mem_closedBall_zero_iff.mpr
      have t := norm_sub_le (x • axis) (x • axis-y)
      rw [sub_sub_cancel,norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at t
      linarith
    rw [← smul_sub,traceField,indicator_of_mem c,norm_smul,Real.norm_of_nonneg (u.pos _)]
    exact mul_le_mul_of_nonneg_left (bd _) (u.pos _)
  rw [integral_mul_const,m,one_mul]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
