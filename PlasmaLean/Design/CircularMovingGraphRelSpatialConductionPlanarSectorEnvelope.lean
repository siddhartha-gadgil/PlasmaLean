/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorCompare

/-! # Dominated convergence of the weighted time envelopes -/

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


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {A : X → ℝ} {G : X → ℝ → ℝ} {M B : ℝ}

/-- Joint measurability of the approximants suffices here. The
arguments producing each line limit may depend on the base point. -/
theorem LinearEnvelope.integral {F : ℕ → X → ℝ → ℝ}
    (a : Integrable A μ) (p : 0 ≤ B)
    (m : ∀ n, Measurable (Function.uncurry (F n))) (bd : ∀ n q t, |F n q t| ≤ M)
    (b : ∀ q, LinearEnvelope T B (fun n => F n q)) :
    LinearEnvelope T ((∫ q, |A q| ∂μ)*B)
      (fun n t => ∫ q, A q * F n q t ∂μ) := by
  have i (n) := weighted_envelope_int a (m n) (bd n) T
  have j (n) := weighted_excess_int a p (m n) (bd n) T
  refine ⟨fun n => (i n).integral_prod_right,
    squeeze_zero (fun n => integral_nonneg fun _ => excess_nonneg _ _ _)
      (fun n => weighted_excess_le a p (m n) (bd n) T) ?_⟩
  have z : (∫ _ : X, (0:ℝ) ∂μ) = 0 := integral_zero _ _
  conv_rhs => rw [← z]
  let d := (volume.restrict (Ioc (0:ℝ) T)).real univ
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := fun n q => |A q| * (∫ t in Ioc 0 T, excessAt B t (F n q t)))
    (f := fun _ => (0:ℝ)) (fun q => |A q| * (M*d))
      ?_ ?_ (a.abs.mul_const _) ?_
  · refine .of_forall fun n => ?_
    simp_rw [← integral_const_mul]
    exact (j n).integral_prod_left.aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun q => ?_
    rw [norm_mul,Real.norm_eq_abs,abs_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (excess_nonneg _ _ _)]
    exact excess_dom p ht.1.le (bd _ _ _)
  refine .of_forall fun q => ?_
  simpa only [mul_zero] using ((b q).excess.const_mul |A q|)

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
