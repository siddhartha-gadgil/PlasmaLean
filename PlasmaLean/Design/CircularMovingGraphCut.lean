/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphLayerScaled
public import PlasmaLean.Design.CircularMovingGraphBallLayer

/-! # Open control volumes with two-sided boundary bounds -/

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
namespace Cuts


open Metric Flights
open scoped NNReal ENNReal

variable {D E : Set Space}

/-- Both sides of the boundary are counted, so the estimate is preserved
by finite unions and intersections. Constants may depend on the cut. -/
structure Regular (D : Set Space) : Prop where
  op : IsOpen D
  bd : Bornology.IsBounded D
  layer : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1,
    volume (thickening t (frontier D)) ≤ ENNReal.ofReal (C*t)

theorem empty : Regular ∅ := by
  refine ⟨isOpen_empty,Bornology.isBounded_empty,1,one_pos,?_⟩
  simp

private theorem combine {S : Set Space} (d : Regular D) (e : Regular E)
    (op : IsOpen S) (bd : Bornology.IsBounded S)
    (sub : frontier S ⊆ frontier D ∪ frontier E) : Regular S := by
  obtain ⟨C,pc,hc⟩ := d.layer
  obtain ⟨B,pb,hb⟩ := e.layer
  refine ⟨op,bd,C+B,by positivity,?_⟩
  intro t ht
  have a := ht.1
  have s : thickening t (frontier S) ⊆ thickening t (frontier D ∪ frontier E) := by
    intro y hy
    obtain ⟨x,hx,k⟩ := mem_thickening_iff.mp hy
    exact mem_thickening_iff.mpr ⟨x,sub hx,k⟩
  rw [thickening_union] at s
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_mono s).trans ((measure_union_le _ _).trans (add_le_add (hc t ht) (hb t ht)))

theorem Regular.union (d : Regular D) (e : Regular E) : Regular (D ∪ E) :=
  combine d e (d.op.union e.op) (d.bd.union e.bd)
    ((frontier_union_subset D E).trans (union_subset_union inter_subset_left inter_subset_right))

theorem Regular.inter (d : Regular D) (e : Regular E) : Regular (D ∩ E) :=
  combine d e (d.op.inter e.op) (d.bd.subset inter_subset_left)
    ((frontier_inter_subset D E).trans (union_subset_union inter_subset_left inter_subset_right))

theorem regular_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) : Regular (ball x r) := by
  refine ⟨isOpen_ball,isBounded_ball,6*(r+1)^2*(π*4/3),by positivity,?_⟩
  intro t ht
  have pt := ht.1
  let a := max 0 (r-t)
  have ha : 0 ≤ a := le_max_left _ _
  have ll : a ≤ r+t := max_le (by positivity) (by linarith)
  have sub : thickening t (frontier (ball x r)) ⊆ ball x (r+t) \ ball x a := by
    intro y hy
    obtain ⟨z,hz,dy⟩ := mem_thickening_iff.mp hy
    have h : dist z x = r := mem_sphere.mp (frontier_ball_subset_sphere hz)
    refine ⟨mem_ball.mpr (by linarith [dist_triangle y z x]),?_⟩
    exact not_lt.mpr (max_le dist_nonneg (by linarith [dist_triangle z y x,dist_comm z y]))
  apply (measure_mono sub).trans
  rw [measure_sdiff (ball_subset_ball ll) measurableSet_ball.nullMeasurableSet
    measure_ball_lt_top.ne,EuclideanSpace.volume_ball_fin_three,
    EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (add_nonneg hr pt.le),
    ← ENNReal.ofReal_pow ha,← ENNReal.ofReal_mul (by positivity : 0 ≤ (r+t)^3),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ a^3),
    ← ENNReal.ofReal_sub _ (by positivity : 0 ≤ a^3 * (π*4/3))]
  apply ENNReal.ofReal_le_ofReal
  have tt := ht.2
  have da : r+t-a ≤ 2*t := by linarith [show r-t ≤ a from le_max_right _ _]
  have la : a ≤ r+1 := by linarith
  have lt : r+t ≤ r+1 := by linarith
  calc
    _ = (r+t-a)*((r+t)^2+(r+t)*a+a^2)*(π*4/3) := by ring
    _ ≤ 2*t*((r+1)^2+(r+1)*(r+1)+(r+1)^2)*(π*4/3) := by gcongr
    _ = _ := by ring


theorem regular_core {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (bd : IsCompact (closure (core R z))) : Regular (core R z) := by
  obtain ⟨a,K,F,pa,lip,sub⟩ := core_square emb
  let C := (a+1)^2 * ((K:ℝ)+2)^3 * (π*4/3)
  refine ⟨emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _,
    bd.isBounded.subset subset_closure,C,by unfold C; positivity,?_⟩
  intro t ht
  have pt := ht.1
  obtain ⟨N,c,card,cov⟩ := layer_grid pa lip pt ht.2
  let r := t + ((K:ℝ)+1)*t
  have pos : 0 < r := by unfold r; positivity
  have s : thickening t (frontier (core R z)) ⊆ ⋃ j, ball (c j) r := by
    intro x hx
    obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov (sub hy))
    exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle _ y _).trans_lt
      (add_lt_add dy (mem_ball.mp hj)))⟩
  apply (measure_mono s).trans
  apply (measure_iUnion_le _).trans
  simp only [EuclideanSpace.volume_ball_fin_three,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow pos.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ r^3),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((a+1)^2/t^2) * (r^3 * (π*4/3)) := by gcongr
    _ = C*t := by unfold C r; field_simp; ring

theorem buffered {S : Set Space} (cp : IsCompact S) (op : IsOpen D) (sub : S ⊆ D) :
    ∃ U, Regular U ∧ S ⊆ U ∧ closure U ⊆ D := by
  obtain ⟨δ,pd,h⟩ := cp.exists_cthickening_subset_open op sub
  obtain ⟨I,cover⟩ := cp.elim_finite_subcover
    (fun x : S => ball x.val δ) (fun _ => isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self pd⟩)
  refine ⟨⋃ x ∈ I, ball x.val δ,?_,cover,?_⟩
  · clear cover
    classical
    induction I using Finset.induction_on with
    | empty => simpa using empty
    | @insert x I _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (regular_ball _ pd.le).union ih
  refine (closure_minimal ?_ isClosed_cthickening).trans h
  intro x hx
  obtain ⟨y,_,e⟩ := mem_iUnion₂.mp hx
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨y,y.property,e⟩)

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
