/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetMeasure

/-! # Lifting local integral convergence through arbitrary sheet coordinates -/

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

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

open WeakSpin

def window (B : Set Tangent) (K : Set Y) := c.chart ⁻¹' (B ×ˢ K)

abbrev localZone (A : ℝ) (D : Set Point) :=
  (volume.restrict (Ioc 0 A)).prod (volume.restrict D)

theorem local_pack (A : ℝ) {B : Set Tangent} {K : Set Y}
    (b : MeasurableSet B) (k : MeasurableSet K) :
    MeasurePreserving c.pack (localZone A (c.window B K))
      ((volume.restrict B).prod (zone A K)) := by
  let μ := volume.restrict (Ioc (0:ℝ) A)
  have h := (c.pack_preserving μ).restrict_preimage
    (b.prod (MeasurableSet.univ.prod k))
  have e : c.pack ⁻¹' (B ×ˢ (univ : Set ℝ) ×ˢ K) =
      (univ : Set ℝ) ×ˢ c.window B K := by
    ext z
    simp only [mem_preimage,mem_prod,pack_apply,chart_apply,project,window,mem_univ,true_and]
  rw [e,← Measure.prod_restrict,← Measure.prod_restrict,← Measure.prod_restrict,
    Measure.restrict_univ] at h
  exact h

theorem local_chart {B : Set Tangent} {K : Set Y}
    (b : MeasurableSet B) (k : MeasurableSet K) :
    MeasurePreserving c.chart (volume.restrict (c.window B K))
      ((volume.restrict B).prod (volume.restrict K)) := by
  rw [Measure.prod_restrict]
  exact c.chart_preserving.restrict_preimage (b.prod k)

theorem lift_small {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {σ : Measure Z} [SFinite σ] {f : ℕ → Z → ℝ}
    {e : X ≃ᵐ Tangent × Z} {B : Set Tangent} (b : IsCompact B)
    (h : MeasurePreserving e μ ((volume.restrict B).prod σ))
    (l : SmallL1 σ f) : SmallL1 μ (fun n x => f n (e x).2) := by
  let τ := volume.restrict B
  let : IsFiniteMeasure τ := ⟨by
    unfold τ; rw [Measure.restrict_apply_univ]; exact b.measure_lt_top⟩
  have i n := (l.finite n).comp_snd τ
  refine ⟨fun n => h.integrable_comp_of_integrable (i n),?_⟩
  have t := l.limit.const_mul (τ.real univ)
  rw [mul_zero] at t
  apply t.congr
  intro n
  refine Eq.trans ?_ (h.integral_comp e.measurableEmbedding (fun y => |f n y.2|)).symm
  rw [integral_prod _ (i n).abs]
  simp [τ,smul_eq_mul]

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
