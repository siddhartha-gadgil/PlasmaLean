/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfIntrinsic
public import PlasmaLean.Design.CircularMovingGraphWallL2Gradient
public import PlasmaLean.Design.CircularMovingGraphWallL2NormalLoad

/-! # One-sided local flux balance in physical variables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.HalfAudit
open WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {f w r s : Label} {U V : Plane → Plane} {E M : ℝ}

variable {i : CurvedFace} {N Ω : Set Space} {σ : ℝ}
    {X : Map3} {Q : Space → Space} {u : Space → ℝ}

/-- Only closed tests supported in N are needed. Heights on any other
sheet intersecting N are zero, so such tests see only this surface.
Use σ = -1 on the inside and σ = +1 on the outside. -/
structure Balance (i : CurvedFace) (N Ω : Set Space) (f : Label)
    (X : Map3) (Q : Space → Space) (σ : ℝ) : Prop where
  square : MemLp Q 2 (volume.restrict Ω)
  sign : σ ^ 2 = 1
  test : ∀ T : Space → Space, ClosedTest (closure Ω) T → tsupport T ⊆ N →
    (∫ x in Ω, ⟪T x,Q x⟫) = σ * i.loadWork f (i.area • X) T

def bulk (Ω : Set Space) (Q : Space → Space) := ∫ x in Ω, ‖Q x‖^2

theorem bulk_nonneg (Ω : Set Space) (Q : Space → Space) : 0 ≤ bulk Ω Q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem pair {T : Space → Space} (h : MemLp T 2 (volume.restrict Ω))
    (k : MemLp Q 2 (volume.restrict Ω)) :
    ⟪h.toLp T,k.toLp Q⟫ = ∫ x in Ω, ⟪T x,Q x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,k.coeFn_toLp] with x ht hq
  rw [ht,hq]

private theorem norm_eq (h : MemLp Q 2 (volume.restrict Ω)) :
    ‖h.toLp Q‖^2 = bulk Ω Q := by
  rw [← real_inner_self_eq_norm_sq,pair h h]
  simp only [real_inner_self_eq_norm_sq,bulk]

theorem compact_gradient (k : HasCompactSupport u) : HasCompactSupport (_root_.gradient u) :=
  (k.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Space).symm) (map_zero _)

theorem supported_gradient (u : Space → ℝ) : tsupport (_root_.gradient u) ⊆ tsupport u :=
  (tsupport_comp_subset (g := (InnerProductSpace.toDual ℝ Space).symm) (map_zero _)
    (fderiv ℝ u)).trans (tsupport_fderiv_subset ℝ)

theorem Balance.bound (b : Balance i N Ω f X Q σ)
    (c : ContDiff ℝ 2 u) (k : HasCompactSupport u) (sub : tsupport u ⊆ N) :
    i.loadWork f (i.area • X) (_root_.gradient u) ^ 2 ≤
      bulk Ω Q * ∫ x in Ω, ‖_root_.gradient u x‖^2 := by
  have v : ClosedTest (closure Ω) (_root_.gradient u) :=
    ⟨univ,isOpen_univ,subset_univ _,(gradient_test c).1.contDiffOn,
      fun x _ => (gradient_test c).2 x⟩
  have h : MemLp (_root_.gradient u) 2 (volume.restrict Ω) :=
    ((gradient_test c).1.continuous.memLp_of_hasCompactSupport
      (μ := volume) (compact_gradient k)).restrict Ω
  have r := pair h b.square
  rw [b.test _ v ((supported_gradient u).trans sub)] at r
  have m := sq_le_sq.mpr ((abs_real_inner_le_norm (h.toLp _) (b.square.toLp _)).trans
    (le_abs_self _))
  rw [r,mul_pow,b.sign,one_mul,mul_pow,norm_eq h,norm_eq b.square,mul_comm] at m
  exact m

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
