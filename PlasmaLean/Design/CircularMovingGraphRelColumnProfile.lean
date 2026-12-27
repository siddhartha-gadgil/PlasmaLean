/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSignal

/-! # Tangency and bounds for the observed magnetic launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {k : MaxwellGroup.Kernel} {h W : ℝ} {H : ℝ → Space}

def profile (k : MaxwellGroup.Kernel) (V : MaxwellGroup.State) (x : ℝ) :=
  readB (k.observe V (x • axis))

theorem profile_cont (k : MaxwellGroup.Kernel) (V : MaxwellGroup.State) :
    Continuous (profile k V) :=
  readB.continuous.comp ((k.observe_smooth V).continuous.comp
    (continuous_id.smul continuous_const))

variable (v : MemLp (traceField axis W H) 2 volume)

theorem profile_tangent (a : ∀ y, H y 2 = 0) (x : ℝ) :
    profile k (RelBackground.coilState v) x 2 = 0 := by
  let g := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp readB
  change g (∫ y, k.f (x • axis - y) • RelBackground.coilState v y) = _
  rw [← g.integral_comp_comm (k.observe_int _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [RelBackground.coil_ae v] with y e
  rw [map_smul,e]
  change k.f _ • readB _ 2 = (0:Space → ℝ) y
  rw [RelBackground.read_magnetic]
  by_cases l : y ∈ closedBall (0:Space) W
  · simp [traceField,l,a]
  simp [traceField,l]

theorem average_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Space → Y} {A : ℝ} (p : k.UnitAt h)
    (b : ∀ᵐ y, ‖g y‖ ≤ A) (x : Space) :
    ‖∫ y, k.f (x-y) • g y‖ ≤ A := by
  have e : (∫ y, k.f (x-y)) = 1 := (integral_sub_left_eq_self _ _ _).trans p.mass
  have i : Integrable (fun y => k.f (x-y)) :=
    Integrable.of_integral_ne_zero (e.symm ▸ one_ne_zero)
  refine (norm_integral_le_of_norm_le (i.mul_const A) ?_).trans_eq ?_
  · filter_upwards [b] with y l
    rw [norm_smul,Real.norm_of_nonneg (p.pos _)]
    exact mul_le_mul_of_nonneg_left l (p.pos _)
  rw [integral_mul_const,e,one_mul]

theorem profile_bound (p : k.UnitAt h) {A : ℝ} (b : ∀ y, ‖H y‖ ≤ A) (x : ℝ) :
    ‖profile k (RelBackground.coilState v) x‖ ≤ A := by
  rw [profile,← RelBackground.incident_eq v k 0,RelBackground.incident_convolution]
  apply average_bound p
  filter_upwards with y
  by_cases j : y ∈ closedBall (0:Space) W
  · rw [traceField,indicator_of_mem j]
    exact b _
  rw [traceField,indicator_of_notMem j,norm_zero]
  exact (norm_nonneg _).trans (b 0)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
