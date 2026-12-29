/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTangency
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitTangential
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitLayerVolume

/-! # A magnetic orbit collar with controlled strips around a given torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

/-- A fixed collar may be chosen inside any prescribed neighborhood of
the reference torus. In particular it precedes the kinetic length scales. -/
structure Follows (k : Collar B) (U A : Set Space) : Prop where
  cover : A ⊆ k.sheet
  compact : IsCompact (closure k.Ω)
  inside : closure k.Ω ⊆ U
  strips : ∃ C > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) (1/2), volume.real (k.strip t) ≤ C*t

variable {V : Set Space} {h : Space → ℝ} {δ : ℝ}

theorem at_edge (s : closure (thickening δ (range K)) ⊆ near_level K h) :
    ∀ z ∈ frontier (thickening δ (range K)), δ ≤ |h z| := by
  intro z hz
  obtain ⟨x,u,w⟩ := interior_subset (s hz.1)
  by_contra! e
  apply hz.2
  rw [isOpen_thickening.interior_eq]
  exact mem_thickening_iff.mpr ⟨x,u,w.trans_lt e⟩

theorem collar_local (e : EmbeddedTorus R Z) (p : 0 < δ)
    (c : ContDiff ℝ 2 h) (w : ∀ q, h (Forms.torusMap R Z q) = 0)
    (z : ∀ x ∈ range (Forms.torusMap R Z), ⟪B x,gradient h x⟫ = 0)
    (j : IsOpen V) (m : ContDiffOn ℝ 1 B V) (n : ∀ x ∈ V, B x ≠ 0)
    (k : cthickening δ (range (Forms.torusMap R Z)) ⊆ V)
    (v : V ⊆ near_level (Forms.torusMap R Z) h) :
    ∃ u : Collar B, Follows u V (range (Forms.torusMap R Z)) := by
  let K := Forms.torusMap R Z
  let D := thickening δ (range K)
  have s : closure D ⊆ cthickening δ (range K) :=
    closure_minimal (thickening_subset_cthickening ..) isClosed_cthickening
  have d := (e.periodicTorus.isCompact_range_torusMap.cthickening).of_isClosed_subset
    isClosed_closure s
  have b := s.trans k
  have u : range K ⊆ D := self_subset_thickening p _
  obtain ⟨A,pa,C,pc,g⟩ := corrector_bounds d j b m n c
  obtain ⟨G,pg,r⟩ := tangential_bound d j b m n c (u.trans subset_closure) (b.trans v) z
  let q : Collar B := ⟨D,h,gradient h,δ,A,C,G,p,pa,pc,pg,isOpen_thickening,c.continuous.continuousOn,
    at_edge (b.trans v),m.continuousOn.mono (subset_closure.trans b),
    fun _ x => n _ (b (subset_closure x)),
    fun x _ => (c.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt,
    fun _ x => (regular_corrector j m n c (b (subset_closure x))).differentiableAt one_ne_zero,
    fun _ x => (g _ (subset_closure x)).1,fun _ x => (g _ (subset_closure x)).2,
    fun _ x => r _ (subset_closure x)⟩
  refine ⟨q,?_,d,b,level_strip e (b.trans v)⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨u (mem_range_self x),w x⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
