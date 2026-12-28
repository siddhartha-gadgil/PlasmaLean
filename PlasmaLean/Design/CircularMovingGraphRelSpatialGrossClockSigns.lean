/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockEndpoints

/-! # Signs and magnitudes of the measured number sources -/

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



theorem count_sign (i : PulseSpecies) (t : ℝ) (ht : t ∈ I) (z : Space) :
    r.input.state.signals.consumption i t z ≤ 0 := by
  have p : 0 ≤ r.input.state.signals.fusion t z := (r.valid.reactions.positive t ht z).1
  rw [Signals.consumption]
  apply neg_nonpos.mpr
  have k := div_nonneg p (show 0 ≤ Fusion.fusionEnergy by norm_num [Fusion.fusionEnergy,Fusion.keV])
  cases i
  · exact k
  · exact k
  exact le_rfl

theorem helium_rate (t : ℝ) (z : Space) :
    r.system.source 3 t z = 10^20 * Operation.transfers a.p (r.phase t z) ∧
      0 ≤ r.system.source 3 t z := by
  have c := Distributed.cells r
  have u := c.si.packed t z
  have k := (Operation.counts a.p u).2.2.2.1
  have b := ((Operation.transfers_meter a.p c.nonneg).bound _ u).1
  rw [Operation.source r.certified.thermal]
  change (10:ℝ)^20 * (∫ p, Rel.Transfer.rawLaw a.p P (r.phase t z) (3,p)) = _ ∧ _
  have e : (∫ p, Rel.Transfer.rawLaw a.p P (r.phase t z) (3,p)) =
      Operation.transfers a.p (r.phase t z) := k
  refine ⟨congrArg ((10:ℝ)^20 * ·) e,?_⟩
  exact mul_nonneg (by positivity) (b.trans_eq k.symm)

theorem electron_sign (t : ℝ) (z : Space) :
    r.input.state.signals.consumption .electron t z = 0 := by
  rw [Signals.consumption,PulseSpecies.burned,neg_zero]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
