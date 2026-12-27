/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunch

/-! # Localization of a planar magnetic profile beyond the occupied ball -/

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

variable {n : Space} {W b : ℝ}

/-- Restrict the planar magnetic field only beyond the region needed for
finite speed. No continuity across the launching interface is assumed. -/
def traceField (n : Space) (W : ℝ) (H : ℝ → Space) :=
  (closedBall (0:Space) W).indicator (fun x : Space => H ⟪x,n⟫)

theorem trace_mem (n : Space) (W : ℝ) {H : ℝ → Space} (m : Measurable H)
    {A : ℝ} (a : ∀ x, ‖H x‖ ≤ A) : MemLp (traceField n W H) 2 volume := by
  have i : MemLp ((closedBall (0:Space) W).indicator fun _ => A) 2 volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) W)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    exact (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (memLp_const _)
  have c : Measurable (fun x : Space => H ⟪x,n⟫) :=
    m.comp (show Continuous (fun x : Space => ⟪x,n⟫) by fun_prop).measurable
  apply i.mono' (c.indicator measurableSet_closedBall).aestronglyMeasurable
  filter_upwards with x
  by_cases h : x ∈ closedBall (0:Space) W
  · simpa only [indicator_of_mem h] using a ⟪x,n⟫
  simp [h]

variable {H : ℝ → Space} (u : MemLp (traceField n W H) 2 volume)

theorem trace_invariant {y : Space} (e : ⟪y,n⟫ = 0) (h : b+‖y‖ ≤ W) :
    Invariant y b (RelBackground.coilState u) := by
  filter_upwards [RelBackground.coil_ae u,
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
      (RelBackground.coil_ae u)] with x c d hx
  rw [mem_ball,dist_zero_right] at hx
  have a : x ∈ closedBall (0:Space) W :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_nonneg y])
  have j : x+y ∈ closedBall (0:Space) W :=
    mem_closedBall_zero_iff.mpr (by linarith [norm_add_le x y])
  refine d.trans (Eq.trans ?_ c.symm)
  simp [traceField, a, j, inner_add_left, e]

variable {T R Z : ℝ} {x₀ : Total} {q : Fin 6 → ℝ} {l r : Seed q}

theorem slab (e : ⇑x₀ =ᵐ[ν] init l r n R Z)
    (p : ‖n‖ = 1) (hb : 0 ≤ b) (hw : b + T + 5 + 2*(b+1) ≤ W)
    (hr : b + T + 3 + 2*(b+1) ≤ R) :
    Slab n T b W x₀ (RelBackground.coilState u) noField :=
  ⟨p,hb,hw,fun _ _ _ _ => rfl, fun _ d h => trace_invariant u d (by linarith),
    fun y d h => init_shift e y d (by linarith)⟩

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
