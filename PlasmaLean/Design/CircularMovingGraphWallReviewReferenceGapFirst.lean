/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapPair

/-! # The first reference gap depends only on the volume of the outer region -/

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

/-- A reference estimate at one sheet. There is no constraint on the
volume or position of the inner body in this predicate. -/
def First (i : CurvedFace) (l a : ℝ) (D : Set Space) : Prop :=
  ∀ (f : Label) (P Q : Space → Space), Square f →
    Inside i l f P → Outside i l D f Q →
    8*a * row i f ≤ bulk (body i) P + bulk D Q

variable {i : CurvedFace} {l a : ℝ} {D N : Set Space}

private theorem failure (p : 0 < a) (h : ¬ First i l a D) :
    ∃ (f : Label) (P Q : Space → Space), Square f ∧ Inside i l f P ∧ Outside i l D f Q ∧
      row i f = 1 ∧ bulk (body i) P + bulk D Q ≤ 8*a := by
  unfold First at h
  push Not at h
  obtain ⟨f,P,Q,s,u,v,b⟩ := h
  have pos := (add_nonneg (bulk_nonneg _ _) (bulk_nonneg _ _)).trans_lt b
  obtain ⟨c,t,z⟩ := normalize (pos_of_mul_pos_right pos (by positivity))
  refine ⟨c • f,c • P,c • Q,s.const_smul c,u.scale c,v.scale c,(row_scale _ _ _).trans z,?_⟩
  rw [bulk_scale,bulk_scale,← mul_add]
  refine (mul_le_mul_of_nonneg_left b.le (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,z,mul_one]

/-- The first gap applies in particular to every outer configuration
whose closed middle annulus is in the specified collar. The number ε is
chosen before the outer chart, its shape, or any of the fields. -/
theorem firstgap (h : Collar i N) (pl : 0 < l) (pa : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : Set Space, MeasurableSet D → closure D ⊆ N →
      volume.real D < ε → First i l a D := by
  by_contra! bad
  choose D m d v r using fun n : ℕ => bad (1 / ((n:ℝ)+1)) (by positivity)
  choose f P Q s u w id e using fun n => failure pa (r n)
  obtain ⟨y,b,F,j,z,weak,t⟩ := cluster (F := atTop) (i := i) pl isOpen_univ
    (subset_univ _) s (fun n => (u n).balance univ) (fun n => (w n).balance univ) e
    (fun n => (id n).le)
  have small : Tendsto (fun n => volume.real (D n)) F (𝓝 0) :=
    (squeeze_zero (fun _ => measureReal_nonneg) (fun n => (v n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left z
  have zero := lowest h pl b weak m (fun n => subset_closure.trans (d n)) small
    (fun n => (w n).sq) (by positivity : 0 ≤ 8*a)
    (fun n => (le_add_of_nonneg_left (bulk_nonneg _ _)).trans (e n))
    (fun n T t => (w n).test T (restrict_test t (d n)))
  have eq : row i y = 1 := tendsto_nhds_unique t
    ((tendsto_const_nhds (x := (1:ℝ))).congr (fun n => (id n).symm))
  exact one_ne_zero (eq.symm.trans (row_zero i zero))

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
