/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxOutward

/-! # The net electronic debit on a volume is storage change plus boundary transport -/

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

variable {D : Set Space}

theorem volume_balance (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (b : ℝ) {u t : ℝ} (h : u ≤ t) :
    (∫ z in D, m.mean b t z) - (∫ z in D, m.mean b u z) + m.outward D b u t =
      ∫ z in D, ∫ s in u..t, m.loss b s z := by
  have i := m.mean_integrable bd b t
  have j := m.mean_integrable bd b u
  have ij : Integrable (fun z => m.mean b t z - m.mean b u z) (volume.restrict D) := i.sub j
  rw [outward_eq m md bd,← integral_sub i j,← integral_add ij (m.flux_integrable bd b u t)]
  exact integral_congr_ae (.of_forall fun z => m.local_balance b h z)

theorem volume_prefix (md : MeasurableSet D) (bd : Bornology.IsBounded D)
    (b : ℝ) {t : ℝ} (h : 0 ≤ t) :
    (∫ z in D, m.mean b t z) + m.outward D b 0 t =
      volume.real D*b + ∫ z in D, ∫ s in (0:ℝ)..t, m.loss b s z := by
  have f := m.volume_balance md bd b h
  simp_rw [initial_mean,setIntegral_const,smul_eq_mul] at f
  linarith only [f]

theorem spent_integrable (bd : Bornology.IsBounded D) (b : ℝ) {u t : ℝ} (h : u ≤ t) :
    IntegrableOn (fun z => ∫ s in u..t, m.loss b s z) D := by
  have a := ((m.mean_integrable bd b t).sub (m.mean_integrable bd b u)).add
    (m.flux_integrable bd b u t)
  exact a.congr_fun_ae (.of_forall fun z => m.local_balance b h z)

end Medium

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
