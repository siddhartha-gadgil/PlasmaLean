/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingEstimate
public import TauCeti.MeasureTheory.Function.ContinuousApproximation

/-! # Bounded continuous multipliers approximate bounded Borel multipliers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : X → ℝ} {M : ℝ}

theorem multiplier_approx (μ : Measure X) [IsFiniteMeasure μ] (m : Measurable a)
    (b : ∀ x, ‖a x‖ ≤ M) :
    ∃ f : ℕ → C(X,ℝ), (∀ n x, ‖f n x‖ ≤ M) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (a x)) := by
  have j : Integrable a μ := Integrable.of_bound m.aestronglyMeasurable M (ae_of_all _ b)
  obtain ⟨f,u,l,k⟩ := exists_seq_continuous_norm_le_tendsto_integral_norm_sub
    (μ:=fun _ : Unit => μ) (fun _ => j) b
  have h : TendstoInMeasure μ (fun n => ⇑(f n)) atTop a := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    have c := ENNReal.tendsto_ofReal (k ())
    rw [ENNReal.ofReal_zero] at c
    refine c.congr' (Eventually.of_forall fun n => ?_)
    have d := (l n ()).sub j
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm d.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm d]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => norm_sub_rev _ _)
  obtain ⟨ns,_,v⟩ := h.exists_seq_tendsto_ae
  exact ⟨fun n => f (ns n),fun n => u _,v⟩

variable {Z : Type} [MeasurableSpace Z] {σ : Measure Z}

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ] in
theorem multiplier_limit {q : Z → X} {v : Z → ℝ} (j : Measurable q)
    (p : Integrable v σ) {f : ℕ → C(X,ℝ)}
    (h : ∀ n x, ‖f n x‖ ≤ M)
    (k : ∀ᵐ z ∂σ, Tendsto (fun n => f n (q z)) atTop (𝓝 (a (q z)))) :
    Tendsto (fun n => ∫ z, f n (q z) * v z ∂σ) atTop (𝓝 (∫ z, a (q z) * v z ∂σ)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => M * ‖v z‖)
    ?_ (p.norm.const_mul M) ?_ ?_
  · exact fun n => ((f n).continuous.measurable.comp j).aestronglyMeasurable.mul
      p.aestronglyMeasurable
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h n _) (norm_nonneg _)
  exact k.mono fun _ e => e.mul tendsto_const_nhds

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
