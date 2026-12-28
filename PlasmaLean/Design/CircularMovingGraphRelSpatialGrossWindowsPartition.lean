/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossWindowsCover

/-! # Partitioning smooth moments by velocity -/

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

namespace Gross.Windows
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks
open Cuts.PhaseMoment

variable {W D A : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}

structure Resolution (i : Fin 4) (δ : ℝ) (S : Finset Space) (h : Space → ℝ)
    (g : Space → Space → ℝ) : Prop where
  smooth : ∀ v ∈ S, ContDiff ℝ ∞ (g v)
  nonneg : ∀ v ∈ S, ∀ p, 0 ≤ g v p
  around : ∀ v ∈ S, Around i (g v) v δ
  sum : ∀ p, ∑ v ∈ S, g v p = h p

def weight (d : 0 < δ) (i : Fin 4) (S : Finset Space) (h : Space → ℝ) (v p : Space) :=
  tint d i v p / total d i S p * h p

theorem Cover.resolve (c : Cover S δ) (d : 0 < δ) (i : Fin 4)
    (a : ContDiff ℝ ∞ h) (n : ∀ p, 0 ≤ h p) :
    Resolution i δ S h (weight d i S h) := by
  have b : ContDiff ℝ ∞ (total d i S) := ContDiff.sum (fun v _ => smooth_tint d i v)
  refine ⟨fun v _ => ((smooth_tint d i v).div b (fun p => (c.positive d i p).ne')).mul a,
    fun v _ p => mul_nonneg (div_nonneg (lamp d v).nonneg (c.positive d i p).le) (n p),?_,?_⟩
  · intro v _ p hp
    exact tint_around d i v p (fun e => hp (by simp [weight,e]))
  · intro p
    simp only [weight,← Finset.sum_mul,← Finset.sum_div]
    change total d i S p / total d i S p * h p = _
    rw [div_self (c.positive d i p).ne',one_mul]

end Gross.Windows

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
