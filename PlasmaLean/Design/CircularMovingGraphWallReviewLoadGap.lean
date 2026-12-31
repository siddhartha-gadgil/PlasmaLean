/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewLoadRiesz
public import PlasmaLean.Design.CircularMovingGraphWallReviewLoadWeight

/-! # From the compactness gaps to the perturbative wall estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open Fields.QSRank WallL2
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {l μ p q E : ℝ} {U V D A : Set Space}
  {f g : Label} {m : CurvedFace → ℝ → ℝ}

/-- An outer test on a larger domain restricts to the smaller one and
its squared norm can only grow. This also works for abstract load bounds,
before there is an exterior field to extend by zero. -/
private theorem enlarge (cp : IsCompact (closure A)) (inc : D ⊆ A)
    (h : LoadBounds i o f g l E D) : LoadBounds i o f g l E A := by
  refine ⟨h.inner,h.outer,h.nonneg,h.first,h.middle,?_⟩
  intro T test
  have m := (test.mem cp).mono_measure (Measure.restrict_mono
    (subset_closure (s := A)) le_rfl)
  exact (h.last T (restrict_test test (closure_mono inc))).trans
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set m.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => @inc _))
      h.nonneg)

/-- The two constants for the half-order terms depend on the reference
faces. The exterior test domain can already be fixed here. The factor
18 pays for three independent Riesz bounds and gives the factor 24 in
the reference test formulation. -/
theorem Second.wall (h : Nested i o) (oi : i.Outward (body i)) (pl : 0 < l)
    (mi : 0 < m i l) (mo : 0 < m o l)
    (cp : IsCompact (closure A)) (inc : range (chart o) ⊆ closure A)
    (inside : range (chart o) ⊆ interior A)
    (gap : Second i o l (18 * (1 + m i l)) (18 * (1 + m o l)) A) :
    WallGap m i o l := by
  have closed (j : CurvedFace) : IsClosed (range (chart j)) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨J,pj,inner⟩ := weighted_estimate pl (closed o).isOpen_compl
    (show range (chart i) ⊆ _ from disjoint_left.mp h.disj)
  obtain ⟨K,pk,outer⟩ := weighted_estimate pl (closed i).isOpen_compl
    (show range (chart o) ⊆ _ from disjoint_left.mp h.disj.symm)
  intro _ _ _
  refine ⟨interior A,J+K,isOpen_interior,inside,add_pos pj pk,?_⟩
  intro D _ _ _ sub f g E data
  have w := enlarge cp (subset_closure.trans (sub.trans interior_subset)) data
  obtain ⟨P,Q,R,u,v,z,cost⟩ := represent_loads h oi cp inc w
  have b := (gap f g P Q R (WallL2.mem data.inner 2) (WallL2.mem data.outer 2) u v z).trans cost
  have bound : (1+m i l)*row i f + (1+m o l)*row o g ≤ E/24 := by
    unfold ReferenceGap.cost at b
    linarith only [b]
  have a : 0 ≤ row i f := weightedRow_nonneg _ _
  have d : 0 ≤ row o g := weightedRow_nonneg _ _
  have small : row i f + row o g ≤ E :=
    by linarith only [bound,data.nonneg,mul_nonneg mi.le a,mul_nonneg mo.le d]
  have xi := inner data.inner (u.balance _) v.inner
    ((le_add_of_nonneg_right (bulk_nonneg _ _)).trans cost)
    ((le_add_of_nonneg_right d).trans small)
  have xo := outer data.outer v.outer (z.balance _)
    ((add_le_add_left (le_add_of_nonneg_left (bulk_nonneg _ _)) _).trans cost)
    ((le_add_of_nonneg_left a).trans small)
  exact ⟨bound,(add_le_add xi xo).trans_eq (add_mul J K E).symm⟩

/-- Fix the first weight before choosing the outer surface. The second
compactness gap applies on a whole closed tube of sufficiently small
volume. Thus every smaller test domain is covered at the same time. -/
theorem First.wall (r : ReferenceStack i o l μ p q U V D) (pl : 0 < l)
    (mi : 0 < m i l) (mo : 0 < m o l)
    (first : First i l (18 * (1 + m i l)) (middle i o))
    {s : ℝ} (ps : 0 < s)
    (off : ∀ x ∈ cthickening s (range (chart o)), 0 < x 0 ^ 2 + x 1 ^ 2) :
    WallGap m i o l := by
  have cp : IsCompact (range (chart o)) := o.emb.periodicTorus.isCompact_range_torusMap
  have c : Collar o (cthickening s (range (chart o))) :=
    ⟨cp.cthickening,self_subset_cthickening _,off⟩
  obtain ⟨ε,pe,second⟩ := small_gap (nested r) c pl (by positivity)
    (show 0 < 18 * (1 + m o l) by positivity) first
  obtain ⟨δ,pd,thin⟩ := measured_collar o pe
  obtain ⟨a,pa,small⟩ := exists_between (lt_min pd ps)
  have sub := cthickening_mono (lt_min_iff.mp small).2.le (range (chart o))
  have cl : IsClosed (cthickening a (range (chart o))) := isClosed_cthickening
  have gap := second _ cl.measurableSet (cl.closure_eq.symm ▸ sub)
    (thin a ⟨pa,(lt_min_iff.mp small).1⟩)
  have inside := (self_subset_thickening pa (range (chart o))).trans
    (thickening_subset_interior_cthickening a _)
  exact gap.wall (nested r) r.oi pl mi mo cp.cthickening.closure
    (inside.trans (interior_subset.trans subset_closure)) inside

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.ReferenceGap
