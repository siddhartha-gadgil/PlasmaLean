/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpin

/-! # Recovering rotation identities at almost every time -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace WeakSpin

open Translate

variable {T : ℝ} {K : Set Y} {φ : Y → ℝ}

abbrev zone (T : ℝ) (K : Set Y) :=
  (volume.restrict (Ioc 0 T)).prod (volume.restrict K)

theorem lift_test (T : ℝ) (k : IsCompact K) (c : Continuous φ) :
    MemLp (fun z : ℝ × Y => φ z.2) 2 (zone T K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  obtain ⟨C,h⟩ := k.exists_bound_of_continuousOn c.continuousOn
  apply MemLp.of_bound (c.measurable.comp measurable_snd).aestronglyMeasurable C
  exact (Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem k.measurableSet)).mono fun _ e => h _ e

theorem probe_set {s : Set ℝ} (h : MeasurableSet s) {G : ℝ × Y → ℝ}
    (i : Integrable (fun z : ℝ × Y => φ z.2 * G z) (zone T K)) :
    (∫ z, (s ×ˢ (univ : Set Y)).indicator (fun z : ℝ × Y => φ z.2) z * G z ∂zone T K) =
      ∫ t in s, (∫ y in K, φ y * G (t,y)) ∂volume.restrict (Ioc 0 T) := by
  have e (z : ℝ × Y) :
      (s ×ˢ (univ : Set Y)).indicator (fun z => φ z.2) z * G z =
      (s ×ˢ (univ : Set Y)).indicator (fun z => φ z.2 * G z) z := by
    by_cases a : z ∈ s ×ˢ (univ : Set Y)
    · simp only [indicator_of_mem a]
    simp only [indicator_of_notMem a,zero_mul]
  simp_rw [e]
  rw [integral_indicator (h.prod MeasurableSet.univ)]
  exact setIntegral_prod _ i.integrableOn |>.trans (by simp)

theorem test_limit {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} {f : Ω → ℝ}
    {u : ℕ → Ω → ℝ} (i : Integrable f σ) (a : ∀ n, Integrable (u n) σ)
    (l : Tendsto (fun n => ∫ z, |u n z - f z| ∂σ) atTop (𝓝 0))
    {w : Ω → ℝ} (m : Measurable w) {C : ℝ} (b : ∀ᵐ z ∂σ, ‖w z‖ ≤ C) :
    Tendsto (fun n => ∫ z, w z * u n z ∂σ) atTop (𝓝 (∫ z, w z * f z ∂σ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := l.const_mul C
  rw [mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => norm_nonneg _)
  intro n
  have x := (a n).bdd_mul m.aestronglyMeasurable b
  have y := i.bdd_mul m.aestronglyMeasurable b
  dsimp only
  rw [← integral_sub x y,← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (x.sub y).norm (((a n).sub i).abs.const_mul C)
  filter_upwards [b] with z hz
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  rw [← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem zone_lp {F : ℝ → Y → ℝ} (k : IsCompact K) (a : Confined T F) :
    MemLp (Function.uncurry F) 2 (zone T K) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  obtain ⟨M,_,b⟩ := a.bound k
  apply MemLp.of_bound a.meas.aestronglyMeasurable M
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem k.measurableSet)] with z h e
  exact b _ (Ioc_subset_Icc_self h) _ e

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
