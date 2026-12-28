/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossOneWay

/-! # Angular measurability for each one-sided strip detector -/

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


namespace Grey


open Bath

namespace Medium

variable (m : Medium)

open Aperture

def rayFluence (b t : ℝ) (n : Direction) (z : Space) :=
  m.fluence b 0 t z (velocity n)

def sideRate (D : Set Space) (b t : ℝ) (out : Bool) (h : ℝ) (n : Direction) :=
  sample D (m.rayFluence b t n) (velocity n) out h / h

def rayFlux (D : Set Space) (b t : ℝ) (out : Bool) (n : Direction) :=
  oneWay D (m.rayFluence b t n) (velocity n) out

def grossFlux (D : Set Space) (b t : ℝ) (out : Bool) :=
  ∫ n, m.rayFlux D b t out n ∂isotropic

variable {D : Set Space}

theorem side_measurable (md : MeasurableSet D) (b t : ℝ) (out : Bool) (h : ℝ) :
    StronglyMeasurable (m.sideRate D b t out h) := by
  let A := {p : Direction × Space | p.2 ∈ edge D out (h • velocity p.1)}
  let F := fun p : Direction × Space => m.rayFluence b t p.1 p.2
  have j := md.preimage (show Measurable (fun p : Direction × Space => p.2) from measurable_snd)
  have k := md.preimage (show Measurable (fun p : Direction × Space => p.2 - h • velocity p.1)
    by have v := velocity_cont; fun_prop)
  have ma : MeasurableSet A := by
    cases out
    · exact j.diff k
    exact k.diff j
  have cf : Continuous F :=
    m.continuous_fluence b 0 t continuous_snd (velocity_cont.comp continuous_fst)
  have g := (cf.stronglyMeasurable.indicator ma).integral_prod_right' (ν:=volume)
  have eq (n : Direction) : m.sideRate D b t out h n =
      (∫ z, A.indicator F (n,z)) / h := by
    rw [sideRate,Aperture.sample,← integral_indicator (edge_meas md out _)]
    congr 1
  rw [funext eq]
  exact (g.measurable.div_const h).stronglyMeasurable

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
