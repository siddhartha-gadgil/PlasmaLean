/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxInterval

/-! # Uniform continuity of interval mass over regular values -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation


variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} {S : Set ℝ}

theorem small_intervals (m : Measurable F) (k : IsCompact S)
    (n : ∀ b ∈ S, ∀ᵐ x ∂μ, F x ≠ b) {δ : ℝ} (p : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ b ∈ S, μ.real {x | |F x-b| ≤ e} < δ := by
  refine k.induction_on (p:=fun U => ∃ e : ℝ, 0 < e ∧ ∀ b ∈ U,
    μ.real {x | |F x-b| ≤ e} < δ) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro _ _ a ⟨e,h,u⟩
    exact ⟨e,h,fun b hb => u b (a hb)⟩
  · rintro U V ⟨e,h,u⟩ ⟨r,j,v⟩
    refine ⟨min e r,lt_min h j,?_⟩
    rintro b (a|a)
    · exact lt_of_le_of_lt (measureReal_mono (fun _ t => le_trans t (min_le_left e r))) (u b a)
    · exact lt_of_le_of_lt (measureReal_mono (fun _ t => le_trans t (min_le_right e r))) (v b a)
  · intro b hb
    obtain ⟨e,he,j⟩ := light_interval m (n b hb) p
    have t := half_pos he
    refine ⟨ball b (e/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ t),
      e/2,t,?_⟩
    intro c hc
    refine lt_of_le_of_lt (measureReal_mono ?_) j
    intro x hx
    change |F x-c| ≤ e/2 at hx
    change |F x-b| ≤ e
    rw [mem_ball,Real.dist_eq] at hc
    linarith [abs_sub_le (F x) c b]

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
