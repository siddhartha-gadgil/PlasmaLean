/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticSlope

/-! # An oscillation estimate independent of angle parametrization -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

open Real CoilControl.SmoothBoundary Fields.QSRank

theorem Covered.oscillation {T : Set Space} {K : ℝ≥0} {N : ℝ} (cov : Covered K T)
    (pn : 0 ≤ N) {f : Space → ℝ} (loc : ∀ x ∈ T, ∀ᶠ y in 𝓝 x,
      y ∈ T → |f y - f x| ≤ N * dist y x) {x y : Space} (hx : x ∈ T) (hy : y ∈ T) :
    |f y - f x| ≤ N * K * (2*π) := by
  obtain ⟨F,lip,rfl⟩ := cov
  let S := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)
  have cp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have cv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have m (a b : ℝ) (ha : a ∈ Icc (0:ℝ) (2*π)) (hb : b ∈ Icc (0:ℝ) (2*π)) :
      dist a b ≤ 2*π := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have g (w : AnglePoint) (hw : w ∈ S) : ∀ᶠ z in 𝓝 w,
      z ∈ S → |f (F z) - f (F w)| ≤ N * K * dist z w := by
    have e := (lip.continuousOn w hw).tendsto.eventually (loc (F w) (mem_image_of_mem F hw))
    rw [eventually_nhdsWithin_iff] at e
    filter_upwards [e] with z ez hz
    rw [mul_assoc]
    exact (ez hz (mem_image_of_mem F hz)).trans
      (mul_le_mul_of_nonneg_left (lip.dist_le_mul _ hz _ hw) pn)
  have b (u v : AnglePoint) (hu : u ∈ S) (hv : v ∈ S) :
      f (F v) - f (F u) ≤ N * K * (2*π) := by
    refine (compact_slope (f:=f ∘ F) cp cv g hu hv).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Prod.dist_eq]
    exact max_le (m _ _ hv.1 hu.1) (m _ _ hv.2 hu.2)
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact abs_sub_le_iff.mpr ⟨b u v hu hv,b v u hv hu⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
