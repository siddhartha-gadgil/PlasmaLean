/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorUniform

/-! # Weighted superposition of signed normal readings under an absolute envelope -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : X → ℝ} {G : X → ℝ → ℝ} {M B : ℝ}

theorem excess_dom {t v : ℝ} (p : 0 ≤ B) (h : 0 ≤ t) (b : |v| ≤ M) :
    excessAt B t v ≤ M :=
  excess_upper ((le_add_of_nonneg_left (mul_nonneg p h)).trans' b) ((abs_nonneg _).trans b)

theorem weighted_envelope_int (a : Integrable A μ)
    (m : Measurable (Function.uncurry G)) (bd : ∀ q t, |G q t| ≤ M) (T : ℝ) :
    Integrable (fun z : X × ℝ => A z.1 * G z.1 z.2)
      (μ.prod (volume.restrict (Ioc 0 T))) := by
  have k := a.comp_fst (volume.restrict (Ioc (0:ℝ) T))
  refine (k.norm.mul_const M).mono'
    (k.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs (G _ _)]
  exact mul_le_mul_of_nonneg_left (bd _ _) (norm_nonneg _)

theorem weighted_excess_int (a : Integrable A μ) (p : 0 ≤ B)
    (m : Measurable (Function.uncurry G)) (bd : ∀ q t, |G q t| ≤ M) (T : ℝ) :
    Integrable (fun z : X × ℝ => |A z.1| * excessAt B z.2 (G z.1 z.2))
      (μ.prod (volume.restrict (Ioc 0 T))) := by
  have k := a.comp_fst (volume.restrict (Ioc (0:ℝ) T))
  have h : Measurable (fun z : X × ℝ => excessAt B z.2 (G z.1 z.2)) :=
    (m.norm.sub (measurable_const.mul measurable_snd)).max measurable_const
  refine (k.norm.mul_const M).mono' (k.abs.aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,
    abs_of_nonneg (excess_nonneg _ _ _)]
  exact mul_le_mul_of_nonneg_left (excess_dom p hz.1.le (bd _ _)) (abs_nonneg _)

theorem weighted_excess_le [SFinite μ] (a : Integrable A μ) (p : 0 ≤ B)
    (m : Measurable (Function.uncurry G)) (bd : ∀ q t, |G q t| ≤ M) (T : ℝ) :
    (∫ t in Ioc 0 T, excessAt ((∫ q, |A q| ∂μ)*B) t (∫ q, A q * G q t ∂μ)) ≤
      ∫ q, |A q| * (∫ t in Ioc 0 T, excessAt B t (G q t)) ∂μ := by
  have i := weighted_envelope_int a m bd T
  have j := weighted_excess_int a p m bd T
  simp_rw [← integral_const_mul (|A _|)]
  rw [integral_integral_swap j]
  refine integral_mono_ae (excess_int i.integral_prod_right _) j.integral_prod_right ?_
  filter_upwards [j.prod_left_ae] with t ht
  refine excess_upper ?_ (integral_nonneg (fun q => mul_nonneg (abs_nonneg _)
    (excess_nonneg _ _ _)))
  have g := (a.abs.mul_const B).mul_const t
  simp only [← integral_mul_const]
  rw [← integral_add g ht,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g.add ht) (.of_forall fun q => ?_)
  change ‖A q * G q t‖ ≤ |A q| * B*t + |A q| * excessAt B t (G q t)
  rw [Real.norm_eq_abs,abs_mul,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (excess_covers _ _ _) (abs_nonneg _)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
