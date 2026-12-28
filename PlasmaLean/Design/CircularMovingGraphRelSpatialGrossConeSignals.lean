/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSpeed

/-! # The sharp cone estimates for every recorded thermal channel -/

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

namespace Gross.Cone
open scoped Interval

variable {D W : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g k : Space → ℝ} {f : ℝ × Space → ℝ}


/-- Counts of all four thermal species, including the actual slow
helium source. The energy of each population includes its own signed
electric work. The measured totals use the reaction and work ledger. -/
structure Ledger (D : Set Space) (y : SI.System W) (g : Signals) : Prop where
  species : ∀ i, Survives D (y.u i).number (y.source i)
  thermal : ∀ i, Survives D ((y.u i).moment (SI.kinetic i)) (y.born i + y.work i)
  particles : ∀ i, Survives D (g.count i) (g.consumption i)
  energy : Survives D g.lab g.heating

theorem ledger (d : Regular D) (sub : D ⊆ W) (y : SI.System W) (p : SI.Powers)
    (mw : MeasurableSet W) (m : y.Moments p) : Ledger D y (y.signals p) := by
  obtain ⟨M,k,h⟩ := y.balances p mw m
  constructor
  · intro i
    obtain ⟨N,g⟩ := y.particles i
    exact (Channel.mk g (fun t _ => ae_of_all _ (number_speed y i t))).survives d sub
  · intro i
    obtain ⟨N,g⟩ := y.energy i
    exact (Channel.mk g (fun t _ => ae_of_all _ (energy_speed y i t))).survives d sub
  · intro i
    exact (Channel.mk (h i) (fun t _ => ae_of_all _ (number_speed y (position i) t))).survives d sub
  exact (Channel.mk k (fun t _ => ae_of_all _ (lab_speed y t))).survives d sub

end Gross.Cone

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
