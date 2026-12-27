/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionLimit

/-! # Measurability and local bounds on the closed time interval -/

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

/-- A jointly measurable family whose values on each closed time slab
over a compact spatial region are confined to some compact set. -/
structure Confined {X W : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] (T : ℝ) (f : ℝ → X → W) : Prop where
  meas : Measurable (Function.uncurry f)
  range : ∀ K : Set X, IsCompact K → ∃ A : Set W, IsCompact A ∧
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, f t x ∈ A

namespace Confined

variable {X W Z : Type} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace W] [MeasurableSpace W] [TopologicalSpace Z] [MeasurableSpace Z]
    {T : ℝ} {f : ℝ → X → W} {g : ℝ → X → Z}

theorem pair (a : Confined T f) (b : Confined T g) :
    Confined T (fun t x => (f t x,g t x)) := by
  refine ⟨a.meas.prodMk b.meas,fun K k => ?_⟩
  obtain ⟨A,m,u⟩ := a.range _ k
  obtain ⟨B,n,v⟩ := b.range _ k
  exact ⟨_,m.prod n,fun t h x l => ⟨u t h x l,v t h x l⟩⟩

theorem through [BorelSpace W] [BorelSpace Z] (a : Confined T f) {h : W → Z} (b : Continuous h) :
    Confined T (fun t x => h (f t x)) := by
  refine ⟨b.measurable.comp a.meas,fun K k => ?_⟩
  obtain ⟨A,m,u⟩ := a.range _ k
  exact ⟨_,m.image b,fun t l x r => mem_image_of_mem _ (u t l x r)⟩

theorem pull [BorelSpace X] [BorelSpace Z] (a : Confined T f) {h : Z → X} (b : Continuous h) :
    Confined T (fun t x => f t (h x)) := by
  refine ⟨a.meas.comp (measurable_fst.prodMk (b.measurable.comp measurable_snd)),fun K k => ?_⟩
  obtain ⟨A,m,u⟩ := a.range _ (k.image b)
  exact ⟨A,m,fun t l x r => u t l _ (mem_image_of_mem _ r)⟩

theorem spatial [BorelSpace X] [BorelSpace W] {f : X → W} (h : Continuous f) : Confined T (fun _ => f) :=
  ⟨h.measurable.comp measurable_snd,fun _ k => ⟨_,k.image h,fun _ _ _ a => mem_image_of_mem _ a⟩⟩

theorem temporal [BorelSpace W] {f : ℝ → W} (h : Continuous f) :
    Confined T (fun t (_ : X) => f t) :=
  ⟨h.measurable.comp measurable_fst,fun _ _ =>
    ⟨_,isCompact_Icc.image h,fun _ a _ _ => mem_image_of_mem _ a⟩⟩

variable {h k : ℝ → X → ℝ}

theorem add (a : Confined T h) (b : Confined T k) : Confined T (fun t x => h t x + k t x) :=
  (a.pair b).through (continuous_fst.add continuous_snd)

theorem sub (a : Confined T h) (b : Confined T k) : Confined T (fun t x => h t x - k t x) :=
  (a.pair b).through (continuous_fst.sub continuous_snd)

theorem mul (a : Confined T h) (b : Confined T k) : Confined T (fun t x => h t x * k t x) :=
  (a.pair b).through (continuous_fst.mul continuous_snd)

theorem pow (a : Confined T h) (n : ℕ) : Confined T (fun t x => h t x ^ n) :=
  a.through (continuous_id.pow n)

end Confined

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
