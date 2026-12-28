/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossCurrentError

/-! # An additive discrepancy with a quadratic bound vanishes -/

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


theorem vanish {δ : ℝ → ℝ → ℝ} {C : ℝ}
    (add : ∀ s ∈ I, ∀ u ∈ I, ∀ t ∈ I, s ≤ u → u ≤ t → δ s t = δ s u + δ u t)
    (bound : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → |δ s t| ≤ C * (t-s)^2)
    (hs : s ∈ I) (ht : t ∈ I) (st : s ≤ t) : δ s t = 0 := by
  have step (n : ℕ) : ∀ s ∈ I, ∀ t ∈ I, s ≤ t →
      |δ s t| ≤ (1/2:ℝ)^n * C * (t-s)^2 := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using bound
    | succ n ih =>
      intro s hs t ht st
      let u := (s+t)/2
      have su : s ≤ u := by dsimp [u]; linarith only [st]
      have ut : u ≤ t := by dsimp [u]; linarith only [st]
      have hu : u ∈ I := ⟨hs.1.trans su,ut.trans ht.2⟩
      rw [add s hs u hu t ht su ut]
      apply ((abs_add_le _ _).trans (add_le_add (ih s hs u hu su) (ih u hu t ht ut))).trans_eq
      dsimp [u]
      rw [pow_succ]
      ring
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have k := ge_of_tendsto ((a.mul_const C).mul_const ((t-s)^2))
    (Eventually.of_forall fun n => step n s hs t ht st)
  simpa using k

end Gross.Current

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
