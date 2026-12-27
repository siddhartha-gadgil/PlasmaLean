/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicDerivative

/-! # Control of the electric and normal terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

open Flight Flight.Species Kernel.Local.Reaction

variable {α A R b : ℝ} {χ f : Y → ℝ} {u : ℝ → ℝ}
    (e : ℝ) (i : Fin 6) {E B : ℝ → Space}

theorem integrable_radial (h : Annulus b R χ) (d : Profile u)
    (cf : ContDiff ℝ ∞ f) (m : Measurable E) (a : ∀ z, ‖E z‖ ≤ A) :
    Integrable (fun y : Y =>
      weight χ (radialSlope u) y * ⟪y.2,charges e i • E y.1⟫ * f y^2) := by
  have cw := (weight_smooth h d.smooth_slope).continuous
  have g : Integrable (fun y => |weight χ (radialSlope u) y| *
      (‖y.2‖ * (‖charges e i‖*A)) * f y^2) :=
    ((cw.abs.mul (continuous_snd.norm.mul continuous_const)).mul (cf.continuous.pow 2)
      ).integrable_of_hasCompactSupport (weight_compact h _).abs.mul_right.mul_right
  have v : Measurable (fun y : Y => ⟪y.2,charges e i • E y.1⟫) :=
    (show Continuous (fun z : Space × Space => ⟪z.1,z.2⟫) from continuous_fst.inner continuous_snd).measurable.comp
      (measurable_snd.prodMk ((measurable_const (a:=charges e i)).smul (m.comp measurable_fst)))
  refine g.mono' ((cw.measurable.mul v).mul (cf.continuous.pow 2).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (f y))]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _)) (sq_nonneg _)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a _) (norm_nonneg _)) (norm_nonneg _)

theorem integrable_transport (h : Annulus b R χ) (d : Profile u)
    (cf : ContDiff ℝ ∞ f) (m : Measurable E) (n : Measurable B) :
    Integrable (fun y => transport e i E B χ u y * f y^2) ∧
    |∫ y, transport e i E B χ u y * f y^2| ≤ ∫ y, weight χ u y * f y^2 := by
  have v : Integrable (fun y => weight χ u y * f y^2) :=
    ((weight_smooth h d.smooth).continuous.mul (cf.continuous.pow 2)
      ).integrable_of_hasCompactSupport (weight_compact h _).mul_right
  have q : Measurable (transport e i E B χ u) := by
    have j : transport e i E B χ u = fun y => deriv beta y.1 * (velocityField e E B i y).1 *
        (weight χ u y / beta y.1) := by
      funext y
      unfold transport weight
      have p := beta_pos y.1
      field_simp
    rw [j]
    exact (((beta_smooth.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
      (velocity_meas e i m n).fst).mul ((weight_smooth h d.smooth).continuous.measurable.div
        (beta_smooth.continuous.measurable.comp measurable_fst))
  have t (y : Y) : |transport e i E B χ u y * f y^2| ≤ weight χ u y * f y^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (f y))]
    exact mul_le_mul_of_nonneg_right (transport_bound e i E B h d y) (sq_nonneg _)
  have l := v.mono' (q.mul (cf.continuous.pow 2).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact t y)
  exact ⟨l,abs_integral_le_integral_abs.trans (integral_mono l.abs v t)⟩

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
