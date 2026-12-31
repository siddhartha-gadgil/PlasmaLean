/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryPaid

/-! # Sharpened volume test and its realization by thin collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}


variable {C₀ : ℝ}

/-- Sufficient, purely reference-volume test for the weighted reserve. -/
def ThinWeighted (v : Device τ β) (C : ℝ) (W : Set Space) :=
  0.00004 * C * volume.real W + collarBill v W <
    0.01106 * (Stability.pulseVolume v.v - volume.real W)

theorem weighted_reserve (d : Loaded b W S w Λ) (bw : Bornology.IsBounded W)
    (mw : MeasurableSet W) (cap : NumberCap J x C₀) (h : M * (w / Λ) ≤ 1 / 2)
    (l : ThinWeighted v C₀ W) : WeightedReserve d := by
  have j := mul_lt_mul_of_pos_left l (pow_pos d.length 3)
  have e := stock_floor v d.length bw mw
  have t := stock_bound d bw mw cap h
  unfold WeightedReserve
  linarith only [j,e,t]

theorem bill_le (v : Device τ β) (bw : Bornology.IsBounded W) :
    collarBill v W ≤ 2636.4 * volume.real W := by
  have a : MeasurableSet (outsideRegion v) := v.v.dom.oo.measurableSet
  have : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact bw.measure_lt_top⟩
  have j := measureReal_add_measureReal_compl (μ:=volume.restrict W) a
  rw [Measure.real,Measure.real,Measure.restrict_apply a,Measure.restrict_apply a.compl,
    Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    inter_comm (outsideRegion v),inter_comm (outsideRegion v)ᶜ] at j
  change volume.real (W ∩ outsideRegion v) + volume.real (W ∩ (outsideRegion v)ᶜ) =
    volume.real W at j
  have n := measureReal_nonneg (μ:=volume) (s:=W ∩ outsideRegion v)
  unfold collarBill
  rw [Set.sdiff_eq]
  linarith only [n,j]

theorem Thin.weighted (l : Thin v C₀ W) (bw : Bornology.IsBounded W) :
    ThinWeighted v C₀ W := by
  have e := bill_le v bw
  unfold Thin at l
  unfold ThinWeighted
  linarith only [l,e,measureReal_nonneg (μ:=volume) (s:=W)]

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
