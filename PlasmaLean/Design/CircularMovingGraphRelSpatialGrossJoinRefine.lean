/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinAnchor

/-! # A single sampled observation works simultaneously at all refinements -/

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
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment

open scoped ProbabilityTheory
variable {W D : Set Space} {i : Fin 4} {y : SI.System W} {h : Space → ℝ}
variable {T : ℕ → Finset Space} {d : ℕ → ℝ} {g : ℕ → Space → Space → ℝ}
variable {a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j)}
    {P : ∀ j, Measure (Route (T j))} {f : ∀ j, Sample → Route (T j)}

/-- An observation and a single uniform variate draw a full route at every
resolution. The route may vary with resolution and with the pinned instant. -/
structure Refinement (h : Space → ℝ)
    (a : ∀ j, ∀ v : T j, Segments D y i (g j v) v (d j))
    (P : ∀ j, Measure (Route (T j))) (f : ∀ j, Sample → Route (T j)) : Prop where
  laws : ∀ j, Realizes h (a j) (P j) (f j)
  simultaneous : ∀ᵐ z ∂source D y i h, (∀ j, Pinned D (d j) z (f j z)) ∧
    Tendsto (fun j => atVelocity (f j) z) atTop (𝓝 (transportVelocity z.1.2))

theorem refinement (c : ∀ j, Cover (T j) (d j)) (b : Tendsto d atTop (𝓝 0))
    (q : ∀ j, Paired h (a j) (P j)) :
    ∃ f, Refinement h a P f := by
  let u (j : ℕ) : Nonempty (T j) := cover_nonempty (c j)
  choose f r using fun j => (q j).realize
  refine ⟨f,r,?_⟩
  filter_upwards [ae_all_iff.mpr (fun j => (r j).pinned)] with z w
  refine ⟨w,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have k : Tendsto (fun j => 2*d j) atTop (𝓝 0) := by simpa using b.const_mul 2
  apply squeeze_zero (fun _ => norm_nonneg _) _ k
  intro j
  rw [norm_sub_rev]
  exact (w j).nearby

theorem Refinement.conditional (r : Refinement h a P f) :
    ∀ᵐ z ∂phaseLaw D (cloud y i h), ∀ᵐ u ∂(volume : Measure unitInterval),
    (∀ j, Pinned D (d j) (z,u) (f j (z,u))) ∧
      Tendsto (fun j => atVelocity (f j) (z,u)) atTop (𝓝 (transportVelocity z.2)) :=
  Measure.ae_ae_of_ae_prod r.simultaneous

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
