/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveyExperiment

/-! # One sharp plane controlling the absolute current of an entire finite list -/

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


variable {τ b η Λ T : ℝ} {d : Device τ b}
    {ι : Type} [Fintype ι] {g : ι → Experiment}

theorem Typical.exclude (h : Typical d ε η Λ) (a : ∀ i, Permitted d ε Λ (g i)) (p : 0 ≤ T) :
    T * rangeMeasure.real {z | ∃ i, T ≤ (g i).spend z} ≤
      Fintype.card ι * (5/9) * (η*|linkedSI d ε Λ|) * (2*SI.light) :=
  batch (fun i => (h _ (a i)).1) _ p

theorem Typical.select (h : Typical d ε η Λ) (a : ∀ i, Permitted d ε Λ (g i))
    (p : 0 ≤ T) {U : Set ℝ}
    (room : Fintype.card ι * (5/9) * (η*|linkedSI d ε Λ|) * (2*SI.light) <
      T * rangeMeasure.real U) :
    ∃ z ∈ U, z ∈ Ioo (-SI.light) SI.light ∧ ∀ i, (g i).regular z ∧
      Small ((g i).trace z) T ∧ Small ((g i).kinetic z) T := by
  have w : ∀ᵐ z ∂rangeMeasure, ∀ i, (g i).regular z := ae_all_iff.mpr fun i => (h _ (a i)).2
  obtain ⟨z,s,k,b,l⟩ := choose_section (fun i => (h _ (a i)).1) p w room
  exact ⟨z,s,k,fun i => ⟨b i, small (b i).1 (l i),small_of_ae (b i).2 (b i).1 (l i)⟩⟩

theorem Typical.common (h : Typical d ε η Λ) (a : ∀ i, Permitted d ε Λ (g i))
    (p : 0 ≤ T) (room : Fintype.card ι * (5/9) * (η*|linkedSI d ε Λ|) < T) :
    ∃ z ∈ Ioo (-SI.light) SI.light, ∀ i, (g i).regular z ∧
      Small ((g i).trace z) T ∧ Small ((g i).kinetic z) T := by
  obtain ⟨z,_,m,b⟩ := h.select a p (U:=univ) (by
    rw [range_mass]
    exact mul_lt_mul_of_pos_right room (mul_pos (by norm_num) light_pos))
  exact ⟨z,m,b⟩


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
