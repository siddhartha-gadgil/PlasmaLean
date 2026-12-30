/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditHalfNormal

/-! # Extension in an arbitrary open neighborhood of a fixed reference face -/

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

variable {C : ℝ}

/-- One extension constant for products of smooth multipliers and finite probes.
The estimate concerns only their Dirichlet energy, with C before squaring. -/
def Extension (i : CurvedFace) (N : Set Space) (C : ℝ) :=
  ∀ (S : Finset FaceMode) (a : Mode) (r : Label) (M : ℝ),
    ContDiff ℝ ∞ r → Periodic r → Bound r M →
    ∃ u : Space → ℝ, ContDiff ℝ 2 u ∧ HasCompactSupport u ∧ tsupport u ⊆ N ∧
      u ∘ i.toTestFace.map = r * RealPoly S a ∧
      SmoothBoundary.dirichlet u ≤ C^2 * M^2 * modeMass S a

theorem extension (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N) :
    ∃ C, 0 < C ∧ Extension i N C := by
  obtain ⟨P,pP,subP,inN⟩ := normal_exists_closure_subset
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed op sub
  obtain ⟨A,pA,h⟩ := i.uniform_fourier_cutoff pP.isClosed_compl
    (disjoint_compl_left_iff_subset.mpr subP)
  refine ⟨√(A+1),by positivity,?_⟩
  intro S a r M c p b
  obtain ⟨u,du,ku,z,t,e⟩ := h S a r M (c.of_le (by simp)) p b
  refine ⟨u,du,ku,?_,funext t,e.trans ?_⟩
  · exact (closure_mono (show Function.support u ⊆ P from fun x hx =>
      Classical.byContradiction fun hn => hx (z x hn))).trans inN
  rw [Real.sq_sqrt (by positivity : 0 ≤ A+1)]
  have m : 0 ≤ modeMass S a := Finset.sum_nonneg fun k _ =>
    mul_nonneg (zero_le_one.trans (Frequency.one_le k 0)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+1) (sq_nonneg _)) m

theorem Extension.price (op : IsOpen N) (sub : range i.toTestFace.map ⊆ N)
    (ex : Extension i N C) (h : Square f) (a : Continuous X) (cu : Continuous U)
    (bal : Balance i N Ω f X Q σ) (proj : Projects i X U) :
    Price f (i.area • U) (C^2 * bulk Ω Q) := by
  apply extend h ((i.area_smooth (n:=1)).continuous.smul cu)
  intro r M c p b S t
  obtain ⟨u,du,ku,su,tr,e⟩ := ex S t r M c p b
  rw [← tr,← read op sub h a bal proj du]
  refine (bal.bound du ku su).trans ?_
  have m := (SmoothBoundary.dirichlet_bound (du.of_le (by norm_num)) ku Ω).trans e
  exact (mul_le_mul_of_nonneg_left m (bulk_nonneg _ _)).trans_eq (by ring)

end Persist.GraphMetric.HalfAudit
end PlasmaLean.Circular.Construction.Flow
