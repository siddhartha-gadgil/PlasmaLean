/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinFibres
public import Mathlib.Probability.Kernel.Representation

/-! # Sampling complete data above a prescribed observation and a uniform seed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}


abbrev Seed (Z : Type) := Z × unitInterval

def uniform (σ : Measure Z) : Measure (Seed Z) := σ.prod volume

theorem uniform_first (σ : Measure Z) [SFinite σ] : (uniform σ).fst = σ := by
  ext U m
  rw [Measure.fst_apply m,uniform,Measure.prod_apply (m.preimage measurable_fst)]
  refine Eq.trans ?_ (lintegral_indicator_one m)
  apply lintegral_congr
  intro z
  by_cases k : z ∈ U
  · have u : Prod.mk z ⁻¹' (Prod.fst ⁻¹' U) = (univ : Set unitInterval) :=
      eq_univ_of_forall fun _ => k
    rw [u,measure_univ,indicator_of_mem k]
    rfl
  have u : Prod.mk z ⁻¹' (Prod.fst ⁻¹' U) = (∅ : Set unitInterval) :=
    eq_empty_of_forall_notMem fun _ => k
  rw [u,measure_empty,indicator_of_notMem k]

theorem sample_kernel (σ : Measure Z) [SFinite σ] (K : Kernel Z Y) [IsMarkovKernel K]
    [Nonempty Y] [StandardBorelSpace Y] :
    ∃ f : Seed Z → Y, Measurable f ∧
      (uniform σ).map (fun p => (p.1,f p)) = σ ⊗ₘ K := by
  obtain ⟨f,m,t⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨Function.uncurry f,m,?_⟩
  ext U b
  have w := measurable_fst.prodMk m
  rw [Measure.map_apply w b,uniform,Measure.prod_apply (b.preimage w),Measure.compProd_apply b]
  apply lintegral_congr
  intro z
  have n : Measurable (f z) := m.comp measurable_prodMk_left
  rw [← t z,Measure.map_apply n (b.preimage measurable_prodMk_left)]
  rfl

/-- The input law may be finite and unnormalized. Even the zero measure
is covered, with no conditioning required at any occupied point. -/
theorem sample_above [Nonempty Y] [StandardBorelSpace Y] [MeasurableEq Z]
    [IsFiniteMeasure μ] (m : Measurable e) (b : μ.map e = σ) :
    ∃ f : Seed Z → Y, Measurable f ∧ (uniform σ).map f = μ ∧
      ∀ᵐ p ∂uniform σ, e (f p) = p.1 := by
  subst σ
  obtain ⟨K,_,k⟩ := fibres (μ:=μ) m
  obtain ⟨f,n,j⟩ := sample_kernel (μ.map e) K
  have u := j.trans k
  refine ⟨f,n,?_,?_⟩
  · have w := congrArg Measure.snd u
    rw [Measure.snd_map_prodMk measurable_fst n] at w
    exact w.trans ((Measure.snd_map_prodMk m measurable_id).trans Measure.map_id)
  have w := graph m μ
  rw [← u] at w
  exact ae_of_ae_map (measurable_fst.prodMk n).aemeasurable w

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
