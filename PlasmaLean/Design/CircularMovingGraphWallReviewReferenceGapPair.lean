/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapCompact

/-! # The two reference balances and their normalization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

abbrev body (i : CurvedFace) := core i.R i.z
abbrev chart (i : CurvedFace) := i.toTestFace.map
abbrev left (i : CurvedFace) (l : ℝ) := (l • i.X) ∘ chart i
abbrev right (i : CurvedFace) (l : ℝ) := (l • i.Y) ∘ chart i
abbrev row (i : CurvedFace) (f : Label) := weightedRow i f f
abbrev bulk (D : Set Space) (V : Space → Space) := Load.energy D V

structure Inside (i : CurvedFace) (l : ℝ) (f : Label) (P : Space → Space) : Prop where
  sq : MemLp P 2 (volume.restrict (body i))
  test : ∀ T, ClosedTest (closure (body i)) T →
    (∫ x in body i, ⟪P x,T x⟫) = -facePair (chart i) (l • i.X) f T

structure Outside (i : CurvedFace) (l : ℝ) (D : Set Space) (f : Label)
    (Q : Space → Space) : Prop where
  sq : MemLp Q 2 (volume.restrict D)
  test : ∀ T, ClosedTest (closure D) T →
    (∫ x in D, ⟪Q x,T x⟫) = facePair (chart i) (l • i.Y) f T

variable {i : CurvedFace} {l : ℝ} {f : Label} {P Q : Space → Space} {D : Set Space}

theorem bulk_nonneg (D : Set Space) (Q : Space → Space) : 0 ≤ bulk D Q :=
  integral_nonneg fun _ => sq_nonneg _

theorem Inside.balance (a : Inside i l f P) (N : Set Space) :
    HalfAudit.Balance i N (body i) f (left i l) P (-1) := by
  refine ⟨a.sq,by norm_num,?_⟩
  intro T t _
  rw [neg_one_mul,← show facePair (chart i) (l • i.X) f T = i.loadWork f (i.area • left i l) T
    from rfl,← a.test T t]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

theorem Outside.balance (a : Outside i l D f Q) (N : Set Space) :
    HalfAudit.Balance i N D f (right i l) Q 1 := by
  refine ⟨a.sq,by norm_num,?_⟩
  intro T t _
  rw [one_mul,← show facePair (chart i) (l • i.Y) f T = i.loadWork f (i.area • right i l) T
    from rfl,← a.test T t]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

theorem bulk_scale (c : ℝ) (D : Set Space) (P : Space → Space) :
    bulk D (c • P) = c^2 * bulk D P := by
  simp only [bulk,Load.energy,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul]

theorem row_scale (c : ℝ) (i : CurvedFace) (f : Label) :
    row i (c • f) = c^2 * row i f := by
  rw [row,row,weightedRow,weightedRow,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_scale (c : ℝ) (i : CurvedFace) (X : Space → Space) (f : Label) (T : Space → Space) :
    facePair (chart i) X (c • f) T = c * facePair (chart i) X f T := by
  simp only [facePair,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem work_scale (c : ℝ) (D : Set Space) (P T : Space → Space) :
    (∫ x in D, ⟪(c • P) x,T x⟫) = c * ∫ x in D, ⟪P x,T x⟫ := by
  simp only [Pi.smul_apply,real_inner_smul_left,integral_const_mul]

theorem Inside.scale (a : Inside i l f P) (c : ℝ) : Inside i l (c • f) (c • P) := by
  refine ⟨a.sq.const_smul c,?_⟩
  intro T t
  rw [work_scale,pair_scale,a.test T t,mul_neg]

theorem Outside.scale (a : Outside i l D f Q) (c : ℝ) : Outside i l D (c • f) (c • Q) := by
  refine ⟨a.sq.const_smul c,?_⟩
  intro T t
  rw [work_scale,pair_scale,a.test T t]

theorem normalize {A : ℝ} (p : 0 < A) : ∃ c : ℝ, 0 < c ∧ c^2 * A = 1 :=
  ⟨(√A)⁻¹,by positivity,by rw [inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']⟩

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
