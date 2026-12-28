/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveyBatch

/-! # An unfiltered section common to a finite family -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation

namespace Sections

open Sample


variable {ι : Type} [Fintype ι] {g : ι → ℝ → ℝ} {Q₀ T : ℝ}

/-- Even after discarding a null set, any interval with length
larger than the exceptional bound contains a common acceptable plane. -/
theorem choose_section (h : ∀ i, Budget (g i) Q₀) (p : 0 ≤ T)
    {P : ℝ → Prop} (a : ∀ᵐ z ∂rangeMeasure, P z)
    {U : Set ℝ}
    (room : Fintype.card ι * (5/9)*Q₀ * (2*SI.light) < T * rangeMeasure.real U) :
    ∃ z ∈ U, z ∈ Ioo (-SI.light) SI.light ∧ P z ∧ ∀ i, g i z < T := by
  by_contra! e
  let Z := {z | ∃ i, T ≤ g i z}
  have le : rangeMeasure U ≤ rangeMeasure Z := by
    apply measure_mono_ae
    filter_upwards [a,ae_restrict_mem measurableSet_Ioo] with z m k u
    exact e z u k m
  have j : rangeMeasure.real U ≤ rangeMeasure.real Z :=
    ENNReal.toReal_mono (measure_ne_top _ _) le
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left j p).trans (batch h T p))) room

theorem choose_band (h : ∀ i, Budget (g i) Q₀) (p : 0 ≤ T)
    {P : ℝ → Prop} (a : ∀ᵐ z ∂rangeMeasure, P z)
    (room : Fintype.card ι * (5/9)*Q₀ < T) :
    ∃ z ∈ Ioo (-SI.light) SI.light, P z ∧ ∀ i, g i z < T := by
  have l : 0 < 2 * SI.light := mul_pos (by norm_num) light_pos
  obtain ⟨z,_,m,j,k⟩ := choose_section h p a (U:=univ) (by
    rw [range_mass]
    exact mul_lt_mul_of_pos_right room l)
  exact ⟨z,m,j,k⟩


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
