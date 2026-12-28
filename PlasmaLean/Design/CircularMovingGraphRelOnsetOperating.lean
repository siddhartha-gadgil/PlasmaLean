/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetLedger

/-! # Operating limits with a predeclared peak-power cap -/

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

variable {h : PulseHistory 10} {g : Geometry} {cap : ℝ≥0} {a : ℝ → PulseRate 10}

structure Admissible (a : ℝ → PulseRate 10) (cap : ℝ≥0) : Prop where
  budget : ∀ t ∈ Retain.I, (a 1).rate t ∈ Icc (0:ℝ) (cap:ℝ)
  cuts : ∀ u ∈ Ioc (0:ℝ) 1, ∀ t ∈ Retain.I, (a u).rate t ∈ Icc (0:ℝ) ((a 1).rate t)

theorem operate (op : PulseOperatingLimits (spatialTarget g) h) (p : Admissible a cap) :
    PulseOperatingLimits (spec g cap) (revise h a) := by
  refine ⟨op.core,op.edge,?_,op.fueling,op.wall,?_,op.alphaAvailable⟩
  · intro t ht
    have v : (h.volume 1).aux.rate t ∈ Icc (0:ℝ) 0 := op.aux t ht
    have e := le_antisymm v.2 v.1
    change (h.volume 1).aux.rate t + (a 1).rate t ∈ Icc (0:ℝ) (cap:ℝ)
    rw [e,zero_add]
    exact p.budget t ht
  intro u hu t ht
  obtain ⟨i,j⟩ := op.localInputs u hu t ht
  have k := p.cuts u hu t ht
  exact ⟨⟨add_nonneg i.1 k.1,add_le_add i.2 k.2⟩,j⟩

theorem input (a : ℝ → PulseRate 10) (h : PulseHistory 10) {t : ℝ} (ht : t ∈ Retain.I) :
    inputAt (revise h a) t = inputAt h t + (a 1).total t := by
  simp only [inputAt,revise,cell,plus_total _ _ ht,add_assoc]

end Booster

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
