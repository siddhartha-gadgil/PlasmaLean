/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailPolarApex
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # The retarded time change for an arbitrary subluminal observer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


/-- Retarded time of a source point seen from a moving detector. -/
def clock (γ : ℝ → Space) (x : Space) (t : ℝ) := t-‖x-γ t‖

theorem clock_regular (a : LipschitzWith v γ) (x : Space) : Continuous (clock γ x) :=
  continuous_id.sub (continuous_const.sub a.continuous).norm

theorem clock_lower (a : LipschitzWith v γ) (p : v < 1) (x : Space) :
    AntilipschitzWith (1-v)⁻¹ (clock γ x) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  have z := (abs_dist_sub_le (γ s) (γ t) x).trans (a.dist_le_mul s t)
  rw [dist_comm (γ s),dist_comm (γ t),dist_eq_norm x,dist_eq_norm x] at z
  have l := abs_add_le (clock γ x s-clock γ x t) (‖x-γ s‖-‖x-γ t‖)
  rw [show clock γ x s-clock γ x t + (‖x-γ s‖-‖x-γ t‖) = s-t by unfold clock; ring] at l
  have j : 0 < 1-(v:ℝ) := sub_pos.mpr (by exact_mod_cast p)
  rw [NNReal.coe_inv,NNReal.coe_sub p.le,NNReal.coe_one,← div_eq_inv_mul,le_div_iff₀ j]
  simp only [Real.dist_eq] at z ⊢
  linarith only [z,l]

theorem clock_map (a : LipschitzWith v γ) (p : v < 1) (x : Space) :
    volume.map (clock γ x) ≤ (((1-v)⁻¹ : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) := by
  apply Measure.le_iff.mpr
  intro D m
  rw [Measure.map_apply (clock_regular a x).measurable m,smul_apply,smul_eq_mul]
  simpa only [hausdorffMeasure_real,ENNReal.rpow_one] using
    (clock_lower a p x).hausdorffMeasure_preimage_le zero_le_one D

theorem clock_integral (a : LipschitzWith v γ) (p : v < 1) (x : Space)
    {f : ℝ → ℝ} (m : Measurable f) (n : ∀ t, 0 ≤ f t) (i : Integrable f) :
    (∫ t, f (clock γ x t)) ≤ (1-(v:ℝ))⁻¹ * ∫ s, f s := by
  rw [← integral_map (clock_regular a x).measurable.aemeasurable m.aestronglyMeasurable]
  refine (integral_mono_measure (clock_map a p x) (ae_of_all _ n)
    (i.smul_measure ENNReal.coe_ne_top)).trans_eq ?_
  rw [integral_smul_measure,ENNReal.coe_toReal,NNReal.coe_inv,NNReal.coe_sub p.le,
    NNReal.coe_one,smul_eq_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
