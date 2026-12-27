/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConfined

/-! # Marginals and Fubini on a time slab -/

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

namespace Confined

variable {X W : Type} [TopologicalSpace X] [MeasurableSpace X] {T : ℝ}

theorem of_bound {Z : Type} [NormedAddCommGroup Z] [MeasurableSpace Z] [ProperSpace Z]
    {g : ℝ → X → Z} {M : ℝ} (m : Measurable (Function.uncurry g))
    (b : ∀ t ∈ Icc 0 T, ∀ x, ‖g t x‖ ≤ M) : Confined T g :=
  ⟨m,fun _ _ => ⟨_,isCompact_closedBall (0:Z) M,fun t ht x _ =>
    mem_closedBall_zero_iff.mpr (b t ht x)⟩⟩

theorem bound {g : ℝ → X → ℝ} (a : Confined T g) {K : Set X} (k : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖g t x‖ ≤ M := by
  obtain ⟨A,l,b⟩ := a.range _ k
  obtain ⟨B,h⟩ := l.exists_bound_of_continuousOn (continuousOn_id (α:=ℝ))
  exact ⟨max 0 B,le_max_left _ _,fun t ht x hx => le_max_of_le_right (h _ (b t ht x hx))⟩

theorem marginal {g : ℝ → X × Y → ℝ} (a : Confined T g) {S : Set Y} (s : IsCompact S)
    (off : ∀ t ∈ Icc 0 T, ∀ x y, y ∉ S → g t (x,y) = 0) :
    Confined T (fun t x => ∫ y, g t (x,y)) := by
  have m : Measurable (fun z : (ℝ × X) × Y => g z.1.1 (z.1.2,z.2)) :=
    a.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨m.stronglyMeasurable.integral_prod_right'.measurable,fun K k => ?_⟩
  obtain ⟨B,_,b⟩ := a.bound (k.prod s)
  refine ⟨_,isCompact_closedBall (0:ℝ) (B * volume.real S),fun t h x l =>
    mem_closedBall_zero_iff.mpr ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (off t h x)]
  exact norm_setIntegral_le_of_norm_le_const s.measure_lt_top fun y hy => b _ h _ ⟨l,hy⟩

variable {J : Type} [TopologicalSpace J] [MeasureSpace J] [BorelSpace J] [T2Space J] [IsLocallyFiniteMeasure (volume : Measure J)]
    [SFinite (volume : Measure J)] {g : ℝ → J → ℝ} {K : Set J}

theorem joint (a : Confined T g) (k : IsCompact K)
    (off : ∀ t ∈ Icc 0 T, ∀ x ∉ K, g t x = 0) :
    Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 T)).prod volume) := by
  obtain ⟨M,p,b⟩ := a.bound k
  have i : Integrable (K.indicator (fun _ => M)) :=
    (integrableOn_const k.measure_lt_top.ne).integrable_indicator k.measurableSet
  have m : Integrable (fun z : ℝ × J => K.indicator (fun _ => M) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) :=
    i.comp_snd (volume.restrict (Ioc 0 T))
  refine m.mono' a.meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with z hz
  have h : z.1 ∈ Icc 0 T := Ioc_subset_Icc_self hz
  by_cases l : z.2 ∈ K
  · rw [indicator_of_mem l]
    exact b _ h _ l
  rw [indicator_of_notMem l,Function.uncurry,off _ h _ l,norm_zero]

end Confined

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
