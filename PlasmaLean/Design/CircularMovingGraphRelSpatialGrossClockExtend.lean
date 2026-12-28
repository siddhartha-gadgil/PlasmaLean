/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockOrder
public import Mathlib.Analysis.Convex.Cone.Extension
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-! # Positive extension on the compact space of histories -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- Transport a positive functional to the range of a linear map.
Positivity forces independence of the preimage used to evaluate it. -/
theorem factor {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [PartialOrder V]
    (e : U →ₗ[ℝ] V) (p : U →ₗ[ℝ] ℝ) (h : ∀ u, 0 ≤ e u → 0 ≤ p u) :
    ∃ l : LinearMap.range e →ₗ[ℝ] ℝ,
      (∀ u, l (e.rangeRestrict u) = p u) ∧ ∀ z : LinearMap.range e, 0 ≤ z.val → 0 ≤ l z := by
  obtain ⟨s,k⟩ := e.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr e.surjective_rangeRestrict)
  have right (z : LinearMap.range e) : e (s z) = z.val :=
    congrArg Subtype.val (DFunLike.congr_fun k z)
  refine ⟨p.comp s,?_,fun z hz => h _ (by rwa [right])⟩
  intro u
  have r := right (e.rangeRestrict u)
  change e _ = e u at r
  have q := h (s (e.rangeRestrict u) - u) (by rw [map_sub,r,sub_self])
  have w := h (u - s (e.rangeRestrict u)) (by rw [map_sub,r,sub_self])
  rw [map_sub] at q w
  exact le_antisymm (sub_nonneg.mp w) (sub_nonneg.mp q)

/-- M. Riesz extension followed by the compact-space Riesz representation
theorem in Tau Ceti. No normalization or strict mass condition is needed. -/
theorem represent {U : Type*} [AddCommGroup U] [Module ℝ U]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : U →ₗ[ℝ] C(Y,ℝ)) (p : U →ₗ[ℝ] ℝ) (h : ∀ u, 0 ≤ e u → 0 ≤ p u)
    (one : ∀ r : ℝ, ∃ u, ∀ y, e u y = r) :
    ∃ μ : Measure Y, IsFiniteMeasure μ ∧ ∀ u, (∫ y, e u y ∂μ) = p u := by
  obtain ⟨l,agree,good⟩ := factor e p h
  have dense (g : C(Y,ℝ)) : ∃ u : LinearMap.range e, 0 ≤ u.val + g := by
    obtain ⟨r,b⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    obtain ⟨u,k⟩ := one r
    refine ⟨e.rangeRestrict u,?_⟩
    intro y
    change 0 ≤ e u y + g y
    have m := b y (mem_univ y)
    rw [Real.norm_eq_abs,abs_le] at m
    rw [k]
    linarith
  let : PosSMulMono ℝ C(Y,ℝ) := by
    constructor
    intro a ha x y h z
    exact mul_le_mul_of_nonneg_left (h z) ha
  obtain ⟨F,a,b⟩ := riesz_extension (PointedCone.positive ℝ C(Y,ℝ)) ⟨e.range,l⟩ good dense
  obtain ⟨μ,reg,m⟩ := F.exists_regular_integral_eq b
  refine ⟨μ,inferInstance,?_⟩
  intro u
  rw [m]
  exact (a (e.rangeRestrict u)).trans (agree u)

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
