/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockAsh

/-! # Exact reaction lifetimes of the thermal spatial populations -/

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


variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


variable {D : Set Space}

/-- D, T and electrons all come from the launch. Removals before
the terminal time are exactly one ion of each fuel per recorded
reaction. No electrons are born or removed. -/
theorem participants (i : PulseSpecies)
    (h : SpatialLaw D (r.input.state.signals.count i)
      (r.input.state.signals.consumption i) μ B E X) :
    (∀ᵐ y ∂μ, B y = 0) ∧ (i = .electron → ∀ᵐ y ∂μ, E y = 10) ∧
    ∀ T : Set ℝ, MeasurableSet T → (10:ℝ) ∉ T → ∀ A ⊆ D, MeasurableSet A →
      μ {y | E y ∈ T ∧ X y (E y) ∈ A} =
        ∫⁻ t in T ∩ Ioc (0:ℝ) 10, ∫⁻ x in A,
          ENNReal.ofReal (i.burned (r.input.state.signals.fusion t x)) := by
  refine ⟨h.launch_only (count_sign r i),?_,?_⟩
  · rintro rfl
    exact h.terminal_only fun t _ z => (electron_sign r t z).ge
  intro T m n A e u
  rw [h.removed m n u e]
  simp only [Signals.consumption,neg_neg]

/-- Slow helium enters exactly at the actual transfers from the fast
population and has no subsequent sink during the interval. -/
theorem helium (h : SpatialLaw D (r.system.u 3).number (r.system.source 3) μ B E X) :
    (∀ᵐ y ∂μ, 0 < B y ∧ E y = 10) ∧
    ∀ T : Set ℝ, MeasurableSet T → ∀ A ⊆ D, MeasurableSet A →
      μ {y | B y ∈ T ∧ X y (B y) ∈ A} =
        ∫⁻ t in T ∩ Ioc (0:ℝ) 10, ∫⁻ x in A,
          ENNReal.ofReal (10^20 * Operation.transfers a.p (r.phase t x)) := by
  have z : ∀ᵐ y ∂μ, B y ≠ 0 := by
    have q := h.rectangle (measurableSet_singleton (0:ℝ)) MeasurableSet.univ
    rw [no_launch_ash,packet_slice] at q
    rw [ae_iff]
    simpa using q
  constructor
  · filter_upwards [z,h.terminal_only (fun t _ x => (helium_rate r t x).2)] with y b e
    exact ⟨lt_of_le_of_ne (h.motion y).first.1 b.symm,e⟩
  intro T m A e u
  obtain ⟨_,_,_,_,_,w,c⟩ := h.accepted
  rw [h.rectangle m u,no_launch_ash,FunLike.coe_zero,Pi.zero_apply,zero_add,
    (w.rates c).packet m e u]
  simp only [fun t x => (helium_rate r t x).1]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
