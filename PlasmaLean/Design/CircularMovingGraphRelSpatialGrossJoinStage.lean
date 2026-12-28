/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinChoice

/-! # The continuation kernel and the exact exchange balance -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}

/-- At a spacetime instant draw one segment together with an instruction
to continue or to terminate at its right endpoint. -/
def step (e : Y → Z) (K : Kernel Z (Y × Bool)) (σ : Measure Z) :=
  (((σ ⊗ₘ K).snd.restrict (more Y)).fst).map e

def terminal (e : Y → Z) (K : Kernel Z (Y × Bool)) (σ : Measure Z) :=
  (((σ ⊗ₘ K).snd.restrict (more Y)ᶜ).fst).map e

structure Stage (μ : Measure Y) (s e : Y → Z) (α β χ : Measure Z)
    (K : Kernel Z (Y × Bool)) : Prop where
  start : Measurable s
  finish : Measurable e
  attached : ∀ᵐ p ∂(α+χ) ⊗ₘ K, s p.2.1 = p.1
  projects : ((α+χ) ⊗ₘ K).snd.fst = μ
  returns : step e K (α+χ) = χ
  ends : terminal e K (α+χ) = β

theorem left_le (u v : Measure Y) : u ≤ u + v :=
  Measure.le_iff.mpr fun _ _ => by rw [add_apply]; exact le_self_add

theorem right_le (u v : Measure Y) : v ≤ u + v :=
  Measure.le_iff.mpr fun _ _ => by rw [add_apply]; exact le_add_self

theorem stage [Nonempty Y] [StandardBorelSpace Y] [MeasurableEq Z]
    [IsFiniteMeasure μ] (a : Measurable s) (b : Measurable e)
    (l : μ.map s = α + χ) (r : μ.map e = β + χ) :
    ∃ K : Kernel Z (Y × Bool), IsMarkovKernel K ∧ Stage μ s e α β χ K := by
  have : IsFiniteMeasure (β + χ) := r ▸ inferInstance
  have : IsFiniteMeasure β := isFiniteMeasure_of_le (β + χ) (left_le _ _)
  have : IsFiniteMeasure χ := isFiniteMeasure_of_le (β + χ) (right_le _ _)
  obtain ⟨u,v,h,j,k⟩ := split b r
  have : IsFiniteMeasure (u+v) := h.symm ▸ inferInstance
  have : IsFiniteMeasure u := isFiniteMeasure_of_le (u+v) (left_le _ _)
  have : IsFiniteMeasure v := isFiniteMeasure_of_le (u+v) (right_le _ _)
  let m := marked u v
  have : IsFiniteMeasure m := by unfold m marked; infer_instance
  have p : m.fst = μ := (marked_fst _ _).trans h
  have q : m.map (s ∘ Prod.fst) = α + χ := by
    rw [← Measure.map_map a measurable_fst,← Measure.fst,p,l]
  obtain ⟨K,w,t⟩ := fibres (μ:=m) (a.comp measurable_fst)
  rw [q] at t
  have g := graph (a.comp measurable_fst) m
  rw [← t] at g
  have n : ((α+χ) ⊗ₘ K).snd = m := by
    rw [t]
    exact (Measure.snd_map_prodMk (a.comp measurable_fst) measurable_id).trans Measure.map_id
  refine ⟨K,w,a,b,g,n ▸ p,?_,?_⟩
  · rw [step,n,show m = marked u v from rfl,marked_more,k]
  rw [terminal,n,show m = marked u v from rfl,marked_last,j]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
