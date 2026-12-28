/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeTotals

/-! # The response bound propagates through one refinement level -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {M : S → Measure Code}

def Response (D : Set Space) (y : SI.System W) (i : Fin 4) (h : Space → ℝ)
    (μ : Measure Code) (ε C : ℝ) :=
  ∀ (F : Probe) (s : ℝ), 0 < s →
    ‖expect F s μ - target F D y i h‖ ≤
      2 * F.scale * ε * occupancy D y i h + 2 * F.bound * s * C

def allowance (D : Set Space) (y : SI.System W) (i : Fin 4) (S : Finset Space)
    (g : Space → Space → ℝ) (C : S → ℝ) :=
  (∑ v : S, mass D y i (g v)) + ∑ v : S, C v

theorem Family.inherit (r : Family D y i δ h g M) (j : Assembly D y i h M P)
    {ε : ℝ} {C : S → ℝ} (k : ∀ v : S, Response D y i (g v) (M v) ε (C v)) :
    Response D y i h (P.map flatten) ε (allowance D y i S g C) := by
  intro F s p
  have b : ‖(∑ v : S, expect F s (M v)) - Tree.target F D y i h‖ ≤
      2 * F.scale * ε * occupancy D y i h + 2 * F.bound * s * ∑ v : S, C v := by
    rw [← r.target,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun v _ => k v F s p)).trans_eq ?_)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,r.occupation j]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (r.loss j F p.le) b).trans_eq (by unfold allowance; ring))

theorem Family.immediate (r : Family D y i δ h g M) (j : Assembly D y i h M P)
    (k : 0 < δ) :
    Response D y i h (P.map flatten) δ
      (allowance D y i S g (fun v => mass D y i (g v))) := by
  apply r.inherit j
  intro v F s p
  exact (r.children v).narrow (r.resolution.around v v.property) F k.le p

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
