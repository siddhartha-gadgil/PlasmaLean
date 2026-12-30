/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapBulk
public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapFirst

/-! # Two nonzero heights in the reference plasma annulus -/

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

variable {i o : CurvedFace} {l : ℝ} {D : Set Space}
    {P Q R : Space → Space} {f g : Label}

abbrev middle (i o : CurvedFace) := body o \ closure (body i)
abbrev magnetic (i o : CurvedFace) (D : Set Space) (P Q R : Space → Space) :=
  bulk (body i) P + bulk (middle i o) Q + bulk D R
abbrev cost (i o : CurvedFace) (a b : ℝ) (f g : Label) :=
  a * row i f + b * row o g

/-- The two traces of the middle field are evaluated separately. This
also permits reference fields with the listed boundary values only. -/
structure Shell (i o : CurvedFace) (l : ℝ) (f g : Label) (Q : Space → Space) : Prop where
  sq : MemLp Q 2 (volume.restrict (middle i o))
  test : ∀ T, ClosedTest (closure (middle i o)) T →
    (∫ x in middle i o, ⟪Q x,T x⟫) =
      facePair (chart i) (l • i.Y) f T - facePair (chart o) (l • o.X) g T

theorem Shell.scale (h : Shell i o l f g Q) (c : ℝ) :
    Shell i o l (c • f) (c • g) (c • Q) := by
  refine ⟨h.sq.const_smul c,?_⟩
  intro T t
  rw [work_scale,pair_scale,pair_scale,h.test T t,mul_sub]

theorem pair_zero {T : Space → Space} (h : tsupport T ⊆ (range (chart i))ᶜ)
    (X : Space → Space) (f : Label) : facePair (chart i) X f T = 0 := by
  have z (q) : T (chart i q) = 0 := by
    by_contra b
    exact h (subset_closure (show chart i q ∈ Function.support T from b)) (mem_range_self q)
  simp [facePair,z]

theorem Shell.inner (h : Shell i o l f g Q) :
    HalfAudit.Balance i (range (chart o))ᶜ (middle i o) f (right i l) Q 1 := by
  refine ⟨h.sq,by norm_num,?_⟩
  intro T t s
  rw [one_mul,← show facePair (chart i) (l • i.Y) f T = i.loadWork f (i.area • right i l) T
    from rfl]
  have e := h.test T t
  rw [pair_zero s,sub_zero] at e
  rw [← e]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

theorem Shell.outer (h : Shell i o l f g Q) :
    HalfAudit.Balance o (range (chart i))ᶜ (middle i o) g (left o l) Q (-1) := by
  refine ⟨h.sq,by norm_num,?_⟩
  intro T t s
  rw [neg_one_mul,← show facePair (chart o) (l • o.X) g T = o.loadWork g (o.area • left o l) T
    from rfl]
  have e := h.test T t
  rw [pair_zero s,zero_sub] at e
  rw [← e]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

def Second (i o : CurvedFace) (l a b : ℝ) (D : Set Space) : Prop :=
  ∀ (f g : Label) (P Q R : Space → Space), Square f → Square g →
    Inside i l f P → Shell i o l f g Q → Outside o l D g R →
    4 * cost i o a b f g ≤ magnetic i o D P Q R

theorem Second.failure {a b : ℝ} (h : ¬ Second i o l a b D) :
    ∃ (f g : Label) (P Q R : Space → Space), Square f ∧ Square g ∧
      Inside i l f P ∧ Shell i o l f g Q ∧ Outside o l D g R ∧
      cost i o a b f g = 1 ∧ magnetic i o D P Q R ≤ 4 := by
  unfold Second at h
  push Not at h
  obtain ⟨f,g,P,Q,R,s,t,u,v,w,e⟩ := h
  have pos := (add_nonneg (add_nonneg (bulk_nonneg _ _) (bulk_nonneg _ _))
    (bulk_nonneg _ _)).trans_lt e
  obtain ⟨c,_,z⟩ := normalize (pos_of_mul_pos_right pos (by norm_num))
  refine ⟨c • f,c • g,c • P,c • Q,c • R,s.const_smul c,t.const_smul c,u.scale c,v.scale c,
    w.scale c,?_,?_⟩
  · rw [cost,row_scale,row_scale,mul_left_comm a,mul_left_comm b,← mul_add]
    exact z
  · rw [magnetic,bulk_scale,bulk_scale,bulk_scale,← mul_add,← mul_add]
    exact (mul_le_mul_of_nonneg_left e.le (sq_nonneg _)).trans_eq
      (by rw [mul_left_comm,z,mul_one])

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
