/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakClock
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # Retarded discrepancy integrated along a path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


def swept (F : Space × ℝ → ℝ) (γ : ℝ → Space) (t : ℝ) (x : Space) :=
  (ball (γ t) t).indicator (fun y => F (y,clock γ y t)) x

theorem swept_nonneg (h : ∀ z, F z ∈ Icc 0 B) (x : Space) :
    0 ≤ swept F γ t x := indicator_nonneg (fun _ _ => (h _).1) _

theorem swept_bound (h : ∀ z, F z ∈ Icc 0 B) (x : Space) :
    ‖swept F γ t x‖ ≤ B := by
  rw [Real.norm_of_nonneg (swept_nonneg h x)]
  by_cases u : x ∈ ball (γ t) t
  · rw [swept,indicator_of_mem u]; exact (h _).2
  rw [swept,indicator_of_notMem u]
  exact (h (x,t)).1.trans (h _).2

theorem swept_meas (m : Measurable F) (a : LipschitzWith v γ) :
    Measurable (Function.uncurry (swept F γ)) := by
  have c := a.continuous
  let S := {z : ℝ × Space | dist z.2 (γ z.1) < z.1}
  have e : Function.uncurry (swept F γ) =
      S.indicator (fun z => F (z.2,clock γ z.2 z.1)) := rfl
  rw [e]
  exact (m.comp (show Measurable (fun z : ℝ × Space => (z.2,clock γ z.2 z.1))
    by unfold clock; fun_prop)).indicator (measurableSet_lt (by fun_prop) measurable_fst)

theorem swept_time (a : LipschitzWith v γ) (p : v < 1) (m : Measurable F)
    (h : ∀ z, F z ∈ Icc 0 B) (x : Space) (T : ℝ) :
    (∫ t in Ioc (0:ℝ) T, swept F γ t x) ≤
      (1-(v:ℝ))⁻¹ * ∫ s in Ioc (0:ℝ) T, F (x,s) := by
  let f := (Ioc (0:ℝ) T).indicator (fun s => F (x,s))
  have n (s) : 0 ≤ f s := indicator_nonneg (fun _ _ => (h _).1) _
  have g : Measurable (fun s => F (x,s)) := m.comp (measurable_const.prodMk measurable_id)
  have i : Integrable f := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact Integrable.of_bound g.aestronglyMeasurable B (ae_of_all _ fun y =>
      (Real.norm_of_nonneg (h _).1).trans_le (h _).2)
  have j : Integrable (fun t => f (clock γ x t)) := ((i.smul_measure ENNReal.coe_ne_top).mono_measure
    (clock_map a p x)).comp_measurable (clock_regular a x).measurable
  conv_rhs => rw [← integral_indicator measurableSet_Ioc]
  refine le_trans ?_ (clock_integral a p x (g.indicator measurableSet_Ioc) n i)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => swept_nonneg h x) j.integrableOn ?_).trans
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => n _) j)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  by_cases r : x ∈ ball (γ t) t
  · have b : clock γ x t ∈ Ioc (0:ℝ) T := by
      rw [mem_ball,dist_eq_norm] at r
      exact ⟨sub_pos.mpr r,(sub_le_self _ (norm_nonneg _)).trans ht.2⟩
    rw [swept,indicator_of_mem r,show f _ = _ from indicator_of_mem b _]
  rw [swept,indicator_of_notMem r]
  exact n _

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
