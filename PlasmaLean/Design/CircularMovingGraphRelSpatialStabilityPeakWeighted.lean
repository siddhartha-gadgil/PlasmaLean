/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSweep
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # A uniform trace estimate along subluminal paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


/-- Sampling the retarded volume along any timelike path costs at most
one inverse speed gap. The support assumption only names a common region
on which to integrate the data. -/
theorem weighted (a : LipschitzWith v γ) (p : v < 1) (m : Measurable F)
    (h : ∀ z, F z ∈ Icc 0 B) {U : Set Space} (fin : volume U ≠ ⊤)
    (inside : ∀ t ∈ Ioc (0:ℝ) T, ball (γ t) t ⊆ U) :
    IntegrableOn (fun t => discrepancy F (γ t,t)) (Ioc (0:ℝ) T) ∧
    (∫ t in Ioc (0:ℝ) T, discrepancy F (γ t,t)) ≤
      (1-(v:ℝ))⁻¹ * ∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr fin
  have i : Integrable (Function.uncurry (swept F γ))
      ((volume.restrict (Ioc (0:ℝ) T)).prod (volume.restrict U)) :=
    Integrable.of_bound (swept_meas m a).aestronglyMeasurable B (ae_of_all _ fun _ => swept_bound h _)
  have j : (fun t => discrepancy F (γ t,t)) =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun t => ∫ x in U, swept F γ t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    unfold swept
    rw [setIntegral_indicator measurableSet_ball,inter_eq_self_of_subset_right (inside t ht)]
    rfl
  have k : Integrable F ((volume.restrict U).prod (volume.restrict (Ioc (0:ℝ) T))) :=
    Integrable.of_bound m.aestronglyMeasurable B (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (h x).1).trans_le (h x).2)
  refine ⟨i.integral_prod_left.congr j.symm,?_⟩
  rw [integral_congr_ae j, integral_integral_swap i,← integral_const_mul]
  exact integral_mono_ae i.integral_prod_right (k.integral_prod_left.const_mul _)
    (ae_of_all _ (fun x => swept_time a p m h x T))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
