/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxDirectional

/-! # Joint continuity of the radiation transport terms -/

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

variable {X : Type} [TopologicalSpace X]
    {z v : X → Space} {h : X → ℝ}

theorem continuous_fluence (b u t : ℝ) (cz : Continuous z) (cv : Continuous v) :
    Continuous (fun x => m.fluence b u t (z x) (v x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=u) (μ:=volume) (f:=fun x s => m.intensity b s (z x) (v x))
    (m.continuous_intensity b (cz.comp continuous_fst) (cv.comp continuous_fst) continuous_snd)
    continuous_const

theorem segment_pair (b : ℝ) (cz : Continuous z) (cv : Continuous v) (ch : Continuous h)
    {s : X → ℝ} (cs : Continuous s) :
    Continuous (fun x => m.segment b (z x) (v x) (h x) (s x)) := by
  have k : Continuous (fun y : X × ℝ =>
      z y.1-(s y.1-h y.1) • v y.1+y.2 • v y.1) := by fun_prop
  exact continuous_average (f:=fun x r =>
    m.exchange b r (z x-(s x-h x) • v x+r • v x) (v x))
    (m.continuous_exchange b k (cv.comp continuous_fst) continuous_snd) cs ch

theorem difference_pair (b u t : ℝ) (cz : Continuous z) (cv : Continuous v)
    (ch : Continuous h) :
    Continuous (fun x => m.difference b u t (z x) (v x) (h x)) := by
  have a (s : ℝ) : Continuous (fun x => average (fun r => m.intensity b r (z x) (v x)) s (h x)) :=
    continuous_average (f:=fun x r => m.intensity b r (z x) (v x))
      (m.continuous_intensity _ (cz.comp continuous_fst) (cv.comp continuous_fst)
        continuous_snd) continuous_const ch
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=u) (s:=fun _ => t) (μ:=volume) (f:=fun x r => m.segment b (z x) (v x) (h x) r)
    (m.segment_pair b (cz.comp continuous_fst) (cv.comp continuous_fst) (ch.comp continuous_fst)
      continuous_snd) continuous_const).add ((a u).sub (a t))

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
