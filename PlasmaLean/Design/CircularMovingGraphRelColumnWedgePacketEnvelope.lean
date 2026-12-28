/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketBase

/-! # Uniform momentum envelope for the discrepancy moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

def envelope (L C : ℝ) : Space → ℝ :=
  (ball (0:Space) (L+1)).indicator (fun p => 2*(1+invSquare p)*C)

def budget (L C : ℝ) := ∑ _i : Fin 6, ∫ p, envelope L C p

theorem envelope_integrable (L C : ℝ) : Integrable (envelope L C) := by
  have i : IntegrableOn invSquare (ball (0:Space) (L+1)) := AngleTest.majorant (L+1) 1
  have c : IntegrableOn (fun _ : Space => (1:ℝ)) (ball (0:Space) (L+1)) :=
    integrableOn_const measure_ball_lt_top.ne
  exact (integrable_indicator_iff measurableSet_ball).2
    (((c.add i).const_mul 2).mul_const C)

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}

namespace Discrepancy

variable (w : Discrepancy T L C m)
include w

theorem majorant (h : Weight ν) (i : Fin 6) (t : ℝ) (x p : Space) (u : p ≠ 0) :
    ‖weighted T m ν i (t,x,p)‖ ≤ envelope L C p := by
  rw [Real.norm_of_nonneg (w.nonneg h i _),envelope]
  by_cases y : p ∈ ball (0:Space) (L+1)
  · rw [indicator_of_mem y]
    exact mul_le_mul (h.major i _ u) (w.box i _).2 (w.box i _).1
      (by have := inv_pos p; positivity)
  · rw [indicator_of_notMem y]
    have z : L+1 ≤ ‖p‖ := by simpa [mem_ball] using y
    exact (w.outside ν i (t,x,p) (by change L < ‖p‖; linarith)).le

theorem fiber (h : Weight ν) (i : Fin 6) (t : ℝ) (x : Space) :
    Integrable (fun p => weighted T m ν i (t,x,p)) := by
  have e : Measurable (fun p => weighted T m ν i (t,x,p)) :=
    (w.measurable h i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (envelope_integrable L C).mono' e.aestronglyMeasurable ?_
  filter_upwards [show ∀ᵐ p : Space, p ≠ 0 by simp [ae_iff]] with p u
  exact w.majorant h i t x p u

theorem mass_le (h : Weight ν) (i : Fin 6) (t : ℝ) (x : Space) :
    (∫ p, weighted T m ν i (t,x,p)) ≤ ∫ p, envelope L C p := by
  refine integral_mono_ae (w.fiber h i t x) (envelope_integrable L C) ?_
  filter_upwards [show ∀ᵐ p : Space, p ≠ 0 by simp [ae_iff]] with p u
  exact (le_abs_self _).trans (w.majorant h i t x p u)

theorem velocity_fiber (h : Weight ν) (i : Fin 6) (t : ℝ) (x : Space) :
    Integrable (fun p => weighted T m ν i (t,x,p) • Average.V (masses i) p) := by
  refine (w.fiber h i t x).mono'
    ((w.fiber h i t x).aestronglyMeasurable.smul
      (Average.V_smooth (masses_pos i)).continuous.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [norm_smul,Real.norm_of_nonneg (w.nonneg h i _)]
  exact mul_le_of_le_one_right (w.nonneg h i _) (Average.V_bound (masses_pos i) p)

end Discrepancy

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
