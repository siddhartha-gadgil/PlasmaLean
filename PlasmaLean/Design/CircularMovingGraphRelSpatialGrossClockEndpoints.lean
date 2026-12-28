/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockMeas

/-! # Lifetimes for one-sided production and removals -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable {T : Set ℝ}

theorem SpatialLaw.launch_only (h : SpatialLaw D ρ S μ B E X)
    (n : ∀ t ∈ I, ∀ x, S t x ≤ 0) : ∀ᵐ y ∂μ, B y = 0 := by
  let C := ({0} : Set ℝ)ᶜ
  have m : MeasurableSet C := (measurableSet_singleton _).compl
  have q := h.rectangle m MeasurableSet.univ
  rw [off_live D ρ m MeasurableSet.univ (show (0:ℝ) ∉ C by simp [C]),no_packet D n] at q
  rw [ae_iff]
  simpa [C] using q

theorem SpatialLaw.terminal_only (h : SpatialLaw D ρ S μ B E X)
    (n : ∀ t ∈ I, ∀ x, 0 ≤ S t x) : ∀ᵐ y ∂μ, E y = 10 := by
  let C := ({10} : Set ℝ)ᶜ
  have m : MeasurableSet C := (measurableSet_singleton _).compl
  have q := h.stops m MeasurableSet.univ
  have p : ∀ t ∈ I, ∀ x, (-S) t x ≤ 0 := fun t ht x => neg_nonpos.mpr (n t ht x)
  rw [off_live D ρ m MeasurableSet.univ (show (10:ℝ) ∉ C by simp [C]),no_packet D p] at q
  rw [ae_iff]
  simpa [C] using q

/-- All births strictly after the launch, with no atom at launch. -/
theorem SpatialLaw.produced (h : SpatialLaw D ρ S μ B E X)
    (m : MeasurableSet T) (n : (0:ℝ) ∉ T) (u : MeasurableSet A) (e : A ⊆ D) :
    μ {y | B y ∈ T ∧ X y (B y) ∈ A} =
      ∫⁻ t in T ∩ Ioc (0:ℝ) 10, ∫⁻ x in A, ENNReal.ofReal (S t x) := by
  obtain ⟨_,_,_,_,_,w,c⟩ := h.accepted
  rw [h.rectangle m u,off_live D ρ m u n,zero_add,(w.rates c).packet m e u]

/-- All removals before the end, with no atom of production at the end. -/
theorem SpatialLaw.removed (h : SpatialLaw D ρ S μ B E X)
    (m : MeasurableSet T) (n : (10:ℝ) ∉ T) (u : MeasurableSet A) (e : A ⊆ D) :
    μ {y | E y ∈ T ∧ X y (E y) ∈ A} =
      ∫⁻ t in T ∩ Ioc (0:ℝ) 10, ∫⁻ x in A, ENNReal.ofReal (-S t x) := by
  obtain ⟨_,_,_,_,_,w,c⟩ := h.accepted
  rw [h.stops m u,off_live D ρ m u n,zero_add,(w.rates c).neg.packet m e u]
  rfl

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
