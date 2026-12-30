/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapShell

/-! # Simultaneous limiting heights on the fixed two-sheet geometry -/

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

variable {i o : CurvedFace} {l a b : ℝ} {N : Set Space}

structure Nested (i o : CurvedFace) : Prop where
  compact : IsCompact (closure (body i))
  middleCompact : IsCompact (closure (middle i o))
  inside : range (chart i) ⊆ closure (body i)
  near : range (chart i) ⊆ closure (middle i o)
  far : range (chart o) ⊆ closure (middle i o)
  disj : Disjoint (range (chart i)) (range (chart o))

variable {D : ℕ → Set Space} {P Q R : ℕ → Space → Space} {f g : ℕ → Label}

theorem heights (h : Nested i o) (c : Collar o N)
    (pl : 0 < l) (pa : 0 < a) (pb : 0 < b)
    (m : ∀ n, MeasurableSet (D n)) (d : ∀ n, closure (D n) ⊆ N)
    (small : Tendsto (fun n => volume.real (D n)) atTop (𝓝 0))
    (s : ∀ n, Square (f n)) (t : ∀ n, Square (g n))
    (u : ∀ n, Inside i l (f n) (P n)) (v : ∀ n, Shell i o l (f n) (g n) (Q n))
    (w : ∀ n, Outside o l (D n) (g n) (R n))
    (id : ∀ n, cost i o a b (f n) (g n) = 1)
    (e : ∀ n, magnetic i o (D n) (P n) (Q n) (R n) ≤ 4) :
    ∃ x y : Label, Square x ∧ a * row i x = 1 ∧ y =ᵐ[cellMeasure] 0 ∧
      ∃ F : Filter ℕ, F.NeBot ∧ Weak F f x ∧ Weak F g y := by
  have r (n) : row i (f n) ≤ 1/a := by
    rw [le_div_iff₀ pa,mul_comm]
    exact (le_add_of_nonneg_right (mul_nonneg pb.le (weightedRow_nonneg _ _))).trans (id n).le
  have t' (n) : row o (g n) ≤ 1/b := by
    rw [le_div_iff₀ pb,mul_comm]
    exact (le_add_of_nonneg_left (mul_nonneg pa.le (weightedRow_nonneg _ _))).trans (id n).le
  have ei (n) : bulk (body i) (P n) + bulk (middle i o) (Q n) ≤ 4 :=
    (le_add_of_nonneg_right (bulk_nonneg _ _)).trans (e n)
  have eo (n) : bulk (middle i o) (Q n) + bulk (D n) (R n) ≤ 4 := by
    apply le_trans _ (e n)
    exact add_le_add_left (le_add_of_nonneg_left (bulk_nonneg _ _)) _
  have cp (j : CurvedFace) : IsClosed (range (chart j)) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨x,sx,F,j,le,wx,cx⟩ := cluster (F := atTop) pl (cp o).isOpen_compl
    (show range (chart i) ⊆ _ from Set.disjoint_left.mp h.disj) s (fun n => (u n).balance _) (fun n => (v n).inner) ei r
  obtain ⟨y,sy,G,k,z,wy,cy⟩ := cluster (F := F) pl (cp i).isOpen_compl
    (show range (chart o) ⊆ _ from Set.disjoint_left.mp h.disj.symm) t (fun n => (v n).outer) (fun n => (w n).balance _) eo t'
  have zero := lowest c pl sy wy m (fun n => subset_closure.trans (d n))
    (small.mono_left (z.trans le)) (fun n => (w n).sq)
    (by norm_num : (0:ℝ) ≤ 4) (fun n => (le_add_of_nonneg_left (bulk_nonneg _ _)).trans (eo n))
    (fun n T t => (w n).test T (restrict_test t (d n)))
  have lim := ((cx.mono_left z).const_mul a).add (cy.const_mul b)
  rw [row_zero o zero,mul_zero,add_zero] at lim
  refine ⟨x,y,sx,tendsto_nhds_unique lim ?_,zero,G,k,fun v h => (wx v h).mono_left z,wy⟩
  exact (tendsto_const_nhds (x := (1:ℝ))).congr fun n => (id n).symm

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
