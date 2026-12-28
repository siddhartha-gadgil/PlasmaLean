/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialMoment

/-! # Spacetime integration against compact spatial probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {R t : ℝ} {f : PhaseMoment.Field G} {a : Space → G →L[ℝ] ℝ}

def pair (R : ℝ) (f : PhaseMoment.Field G) (a : Space → G →L[ℝ] ℝ)
    (z : ℝ × Space) := a z.2 (mean R f z.1 z.2)

omit [CompleteSpace G] in
theorem pair_int (w : Major R f) (ca : Continuous a) (ka : HasCompactSupport a)
    (t : ℝ) :
    Integrable (fun x => pair R f a (t,x)) ∧ Integrable (pair R f a) (Column.strip t) := by
  obtain ⟨M,b⟩ := w.uniform
  have m : Measurable (pair R f a) := by
    have q : Measurable (fun z : ℝ × Space => mean R f z.1 z.2) := w.meas_mean
    unfold pair
    fun_prop
  have j := (ca.norm.integrable_of_hasCompactSupport (μ := volume) ka.norm).mul_const M
  have l (s : ℝ) (x : Space) : ‖pair R f a (s,x)‖ ≤ ‖a x‖ * M :=
    ((a x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (b s x) (norm_nonneg _))
  have u (s : ℝ) : Integrable (fun x => pair R f a (s,x)) :=
    j.mono' (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ (l s))
  refine ⟨u t,(integrable_prod_iff m.aestronglyMeasurable).mpr ⟨ae_of_all _ u,?_⟩⟩
  apply Integrable.of_bound
    (StronglyMeasurable.integral_prod_right m.norm.stronglyMeasurable).aestronglyMeasurable
      (∫ x, ‖a x‖ * M)
  filter_upwards with s
  exact norm_integral_le_of_norm_le j (ae_of_all _ (fun x => by rw [norm_norm]; exact l s x))

omit [CompleteSpace G] in
theorem pair_time (w : Major R f) (ca : Continuous a) (ka : HasCompactSupport a)
    (ht : t ∈ Icc (0:ℝ) 10) :
    IntervalIntegrable (fun s => ∫ x, pair R f a (s,x)) volume 0 t :=
  (w.timed ca ka).mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact Icc_subset_Icc_right ht.2)

theorem region_extend {φ : Weight} {t : ℝ} (a : Test φ)
    (j : Spacetime → ℝ)
    (off : ∀ s ∈ Ioo 0 t, ∀ x, WithLp.toLp 2 (s,x) ∉ region t φ →
      j (WithLp.toLp 2 (s,x)) = 0) :
    (∫ x in region t φ, j x) = ∫ u, j (WithLp.toLp 2 u) ∂Column.strip t := by
  let D := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm.toHomeomorph
  have mp : MeasurePreserving D volume volume := WithLp.volume_preserving_toLp ℝ Space
  have m := (region_bounds a t).1
  have e : Column.strip t = volume.restrict (Ioo 0 t ×ˢ (univ : Set Space)) := by
    rw [Column.strip,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,Measure.volume_eq_prod,
      ← Measure.prod_restrict,Measure.restrict_univ]
  rw [e]
  have eq : ((region t φ).indicator j ∘ D) =ᵐ[volume.restrict
      (Ioo 0 t ×ˢ (univ : Set Space))] fun x => j (WithLp.toLp 2 x) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with x hx
    by_cases b : D x ∈ region t φ
    · exact indicator_of_mem b _
    rw [Function.comp_apply,indicator_of_notMem b]
    exact (off _ hx.1 _ b).symm
  rw [← integral_indicator m,← mp.integral_comp D.measurableEmbedding,← integral_congr_ae eq]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact indicator_of_notMem (fun b : D x ∈ region t φ => hx ⟨b.1,mem_univ _⟩) _

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
