/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Splitting a finite ensemble at a common endpoint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}

/-- Disintegrate over a measurable point of a segment, preserving all
other data carried by that segment. -/
theorem fibres [Nonempty Y] [StandardBorelSpace Y] [IsFiniteMeasure μ] (m : Measurable e) :
    ∃ K : Kernel Z Y, IsMarkovKernel K ∧
      μ.map e ⊗ₘ K = μ.map (fun y => (e y, y)) := by
  let ρ := μ.map (fun y => (e y,y))
  have q : ρ.fst = μ.map e := Measure.fst_map_prodMk m measurable_id
  exact ⟨ρ.condKernel,inferInstance,q ▸ Measure.disintegrate ρ ρ.condKernel⟩

theorem graph [MeasurableEq Z] (m : Measurable e) (μ : Measure Y) :
    ∀ᵐ p ∂μ.map (fun y => (e y, y)), e p.2 = p.1 := by
  apply (ae_map_iff (p:=fun p : Z × Y => e p.2 = p.1)
    (m.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (m.comp measurable_snd) measurable_fst)).mpr
  exact ae_of_all _ fun _ => rfl

theorem project (m : Measurable e) {ρ : Measure (Z × Y)}
    (h : ∀ᵐ p ∂ρ, e p.2 = p.1) : ρ.snd.map e = ρ.fst := by
  rw [Measure.snd,Measure.map_map m measurable_snd,Measure.fst]
  exact Measure.map_congr h

/-- A split of one endpoint projection lifts to a split of the whole
measure, without changing the conditional data over that endpoint. -/
theorem split [Nonempty Y] [StandardBorelSpace Y] [MeasurableEq Z]
    [IsFiniteMeasure μ] [IsFiniteMeasure β] [IsFiniteMeasure χ]
    (m : Measurable e) (h : μ.map e = β + χ) :
    ∃ u v : Measure Y, u + v = μ ∧ u.map e = β ∧ v.map e = χ := by
  obtain ⟨K,k,r⟩ := fibres (μ:=μ) m
  rw [h,Measure.compProd_add_left] at r
  have b := graph m μ
  rw [← r,ae_add_measure_iff] at b
  refine ⟨(β ⊗ₘ K).snd,(χ ⊗ₘ K).snd,?_,(project m b.1).trans
    (Measure.fst_compProd _ _),(project m b.2).trans (Measure.fst_compProd _ _)⟩
  rw [← Measure.snd_add,r]
  exact (Measure.snd_map_prodMk m measurable_id).trans Measure.map_id

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
