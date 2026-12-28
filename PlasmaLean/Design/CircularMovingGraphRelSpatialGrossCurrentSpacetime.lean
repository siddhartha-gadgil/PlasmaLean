/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentClosed
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Operations

/-! # Reading currents as vector measures in spacetime -/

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

namespace Gross.Current
open scoped Interval
open Gross.Clock Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {u v : ℝ × Y → Space}

def slab (μ : Measure Y) (t : ℝ) : Measure (ℝ × Y) :=
  (volume.restrict (Ioc 0 t)).prod μ

def graph (u : ℝ × Y → Space) (p : ℝ × Y) := (p.1,u p)

/-- Current as a vector measure on spacetime. -/
def spacetime (μ : Measure Y) (u v : ℝ × Y → Space) : VectorMeasure (ℝ × Space) Space :=
  ((slab μ 10).withDensityᵥ v).map (graph u)

theorem spacetime_apply (m : Measurable u) (i : Integrable v (slab μ 10))
    {C : Set (ℝ × Space)} (c : MeasurableSet C) :
    spacetime μ u v C = ∫ p in (graph u) ⁻¹' C, v p ∂slab μ 10 := by
  have g : Measurable (graph u) := measurable_fst.prodMk m
  rw [spacetime,VectorMeasure.map_apply _ g c,withDensityᵥ_apply i (c.preimage g)]

theorem slab_restrict [SFinite μ] (t : ℝ) :
    (slab μ 10).restrict (Prod.fst ⁻¹' Iic t) = slab μ (max 0 (min 10 t)) := by
  have h : Prod.fst ⁻¹' Iic t = (Iic t ×ˢ (univ : Set Y)) := by ext; simp
  have k : Ioc (0:ℝ) (max 0 (min 10 t)) = Ioc 0 (min 10 t) := by
    rcases le_total 0 (min 10 t) with e|e
    · rw [max_eq_right e]
    rw [max_eq_left e,Ioc_eq_empty_of_le e,Ioc_self]
  rw [h,slab,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict
    measurableSet_Iic,inter_comm,Ioc_inter_Iic,slab,k]

theorem cylinder [SFinite μ] (m : Measurable u) (i : Integrable v (slab μ 10))
    (a : IsClosed A) (t : ℝ) :
    spacetime μ u v (Iic t ×ˢ A) =
      ∫ p in u ⁻¹' A, v p ∂slab μ (max 0 (min 10 t)) := by
  have c : (graph u) ⁻¹' (Iic t ×ˢ A) = (u ⁻¹' A) ∩ (Prod.fst ⁻¹' Iic t) := by
    ext p
    exact and_comm
  rw [spacetime_apply m i (measurableSet_Iic.prod a.measurableSet),c,
    ← slab_restrict t,Measure.restrict_restrict (a.measurableSet.preimage m)]

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
