/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSpinTest

/-! # Identification of the weak angular derivative on each compact region -/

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

variable {T : ℝ} {K : Set Y} {F : ℝ → Y → ℝ} {U : ℕ → ℝ → Y → ℝ}
    {G : ℝ × Y → ℝ} {j : Fin 3}

theorem parts (k : IsCompact K) (f : Confined T F)
    (u : ∀ n, Confined T (U n)) (d : ∀ n t, ContDiff ℝ ∞ (U n t))
    (a : ∀ n, Confined T (fun t => rotation j (U n t)))
    (l : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ y in K,
      |U n t y - F t y|) atTop (𝓝 0))
    (g : MemLp G 2 (zone T K))
    (e : ∀ w : ℝ × Y → ℝ, MemLp w 2 (zone T K) →
      Tendsto (fun n => ∫ z, w z * rotation j (U n z.1) z.2 ∂zone T K)
        atTop (𝓝 (∫ z, w z * G z ∂zone T K)))
    {φ : Y → ℝ} (c : ContDiff ℝ ∞ φ) (s : tsupport φ ⊆ K) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      (∫ y in K, φ y * G (t,y)) = -(∫ y in K, rotation j φ y * F t y) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact k.measure_lt_top⟩
  have q := (rotation_smooth c j).continuous
  have p := lift_test T k c.continuous
  have r := lift_test T k q
  have b := zone_lp k f
  have m (n) := zone_lp k (u n)
  have i := b.integrable (by norm_num)
  have o n := (m n).integrable (by norm_num)
  have v : Tendsto (fun n => ∫ z, |U n z.1 z.2 - F z.1 z.2| ∂zone T K)
      atTop (𝓝 0) := l.congr (fun n => (integral_prod _ ((o n).sub i).abs).symm)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (p.integrable_mul g).integral_prod_left (r.integrable_mul b).integral_prod_left.neg
  intro S h _
  let A := S ×ˢ (univ : Set Y)
  have ha : MeasurableSet A := h.prod MeasurableSet.univ
  have left := e _ (p.indicator ha.nullMeasurableSet)
  let w := A.indicator (fun z : ℝ × Y => rotation j φ z.2)
  have mw : Measurable w := (q.measurable.comp measurable_snd).indicator ha
  obtain ⟨C,bound⟩ := k.exists_bound_of_continuousOn q.continuousOn
  have bw : ∀ᵐ z ∂zone T K, ‖w z‖ ≤ |C| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem k.measurableSet)] with z hz
    by_cases l : z ∈ A
    · rw [show w z = _ from indicator_of_mem l _]
      exact (bound _ hz).trans (le_abs_self _)
    simp [w,indicator_of_notMem l]
  have right := (test_limit i o v mw bw).neg
  simp only [Pi.neg_apply,Pi.mul_apply]
  rw [integral_neg,← probe_set (G:=G) h (p.integrable_mul g),
    ← probe_set (G:=Function.uncurry F) h (r.integrable_mul b)]
  refine tendsto_nhds_unique left (right.congr ?_)
  intro n
  dsimp only [w,A]
  erw [probe_set h (r.integrable_mul (m n)),
    probe_set h (p.integrable_mul (zone_lp k (a n))),← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  have hc : HasCompactSupport φ := k.of_isClosed_subset (isClosed_tsupport _) s
  have eq := (rotation_parts j (c.of_le (by simp)) ((d n t).of_le (by simp)) (Or.inl hc)).2.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [rotation,fderiv_of_notMem_tsupport ℝ (mt (@s y) hy)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (mt (@s y) hy)])]
  simpa only [Function.uncurry,mul_comm] using eq.symm

end WeakSpin

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
