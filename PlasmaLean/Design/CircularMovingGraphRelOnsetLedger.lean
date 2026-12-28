/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetReturn

/-! # Heating and matching additional losses on the control-volume ledgers -/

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


namespace Booster

open Grey PhotonCost

def plus (p q : PulseRate 10) : PulseRate 10 :=
  ⟨fun t => p.rate t + q.rate t,p.integrable.add q.integrable⟩

theorem plus_total (p q : PulseRate 10) {t : ℝ} (h : t ∈ Retain.I) :
    (plus p q).total t = p.total t + q.total t :=
  intervalIntegral.integral_add (p.intervalIntegrable_prefix h) (q.intervalIntegrable_prefix h)

/-- The extra budget covers net cyclotron exchange and the change
of controlled exhaust together. The free–free channel is unchanged.
Auxiliary input is metered as power when it is absorbed. -/
def cell (v : PulseVolume 10) (a : PulseRate 10) : PulseVolume 10 :=
  {v with aux := plus v.aux a, otherLoss := plus v.otherLoss a}

def revise (h : PulseHistory 10) (a : ℝ → PulseRate 10) : PulseHistory 10 :=
  {h with volume := fun r => cell (h.volume r) (a r)}

/-- The revised contract predeclares a finite peak power in watts
and retains the full absorbed-gain and other operating targets. -/
def spec (g : Geometry) (cap : ℝ≥0) : PulseSpec :=
  {spatialTarget g with auxLimit := fun _ => cap}

theorem heat (v : PulseVolume 10) (a : PulseRate 10) {t : ℝ} (ht : t ∈ Retain.I) :
    (cell v a).remainingHeat t = v.remainingHeat t := by
  simp only [cell,PulseVolume.remainingHeat,plus_total _ _ ht]
  ring

variable {h : PulseHistory 10} {g : Geometry} {cap : ℝ≥0} {a : ℝ → PulseRate 10}

theorem transport (tr : FinitePulseTransport (spatialTarget g) h) :
    FinitePulseTransport (spec g cap) (revise h a) := by
  refine ⟨?_,tr.particlesBalance,?_,tr.particleBudget⟩
  · intro u hu t ht
    dsimp only [revise]
    erw [heat (h.volume u) (a u) ht]
    exact tr.energyBalance u hu t ht
  intro u hu t ht
  dsimp only [revise]
  erw [heat (h.volume u) (a u) ht]
  exact tr.heatBudget u hu t ht

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
