/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
import TauCeti.MeasureTheory.Measure.InterBall
public import PlasmaLean.Design.CircularMovingGraphCut

/-! # Interpolating nested volumes without changing their prescribed knots -/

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


open Metric
variable {D E S : Set Space}

private theorem continuous_ball (S : Set Space) :
    Continuous (fun r : ℝ => volume.real (S ∩ ball (0:Space) r)) := by
  have c : Continuous (fun r : ℝ => volume.real (closedBall (0:Space) r)) := by
    simp only [Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball,
      EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal']
    fun_prop
  have d : Continuous (fun r : ℝ => volume.real (S ∩ closedBall (0:Space) r)) :=
    continuous_iff_continuousAt.mpr fun _ =>
      TauCeti.continuousAt_measureReal_inter_closedBall _ _ c.continuousAt
  refine d.congr fun r => measureReal_congr ?_
  have eq := ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume (0:Space) r).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  filter_upwards [eq] with x hx
  exact and_congr Iff.rfl hx.symm

def Sweep (D E S : Set Space) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ S = D ∪ (E ∩ ball (0:Space) r)

theorem Sweep.base (h : Sweep D E S) : D ⊆ S := by
  obtain ⟨r,_,rfl⟩ := h
  exact subset_union_left

theorem Sweep.top (h : Sweep D E S) (sub : D ⊆ E) : S ⊆ E := by
  obtain ⟨r,_,rfl⟩ := h
  exact union_subset sub inter_subset_left

theorem Sweep.regular (h : Sweep D E S) (d : Regular D) (e : Regular E) : Regular S := by
  obtain ⟨r,hr,rfl⟩ := h
  exact d.union (e.inter (regular_ball _ hr))

theorem Sweep.chain {T : Set Space} (a : Sweep D E S) (b : Sweep D E T) :
    S ⊆ T ∨ T ⊆ S := by
  obtain ⟨x,_,rfl⟩ := a
  obtain ⟨y,_,rfl⟩ := b
  rcases le_total x y with h|h
  · exact Or.inl (union_subset_union_right D (inter_subset_inter_right _ (ball_subset_ball h)))
  · exact Or.inr (union_subset_union_right D (inter_subset_inter_right _ (ball_subset_ball h)))

theorem sweep_exists (d : Regular D) (e : Regular E) (sub : D ⊆ E) {a : ℝ}
    (h : a ∈ Icc (volume.real D) (volume.real E)) :
    ∃ S, Sweep D E S ∧ volume.real S = a := by
  obtain ⟨r,hr⟩ := e.bd.subset_ball 0
  let f := fun t : ℝ => D ∪ (E ∩ ball (0:Space) t)
  have c : Continuous (fun t => volume.real (f t)) := by
    refine (continuous_const (y := volume.real D) |>.add (continuous_ball (E \ D))).congr ?_
    intro t
    have eq : f t = D ∪ ((E \ D) ∩ ball (0:Space) t) := by unfold f; grind
    rw [eq,measureReal_union (by grind) ((e.op.measurableSet.diff d.op.measurableSet).inter
      measurableSet_ball) d.bd.measure_lt_top.ne
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)]
    rfl
  have eq : f (max 0 r) = E := by
    have hh := hr.trans (ball_subset_ball (le_max_right 0 r))
    unfold f
    grind
  have zero : f 0 = D := by simp [f]
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc (le_max_left 0 r) c.continuousOn
    (show a ∈ Icc (volume.real (f 0)) (volume.real (f (max 0 r))) by rwa [zero,eq])
  exact ⟨f t,⟨t,ht.1,rfl⟩,et⟩


structure Chain (D E : Set Space) (P : Set Space → Prop) : Prop where
  left : P D
  right : P E
  range : ∀ S, P S → D ⊆ S ∧ S ⊆ E ∧ Regular S
  total : ∀ S T, P S → P T → S ⊆ T ∨ T ⊆ S
  onto : ∀ a ∈ Icc (volume.real D) (volume.real E), ∃ S, P S ∧ volume.real S = a

theorem sweep_chain (d : Regular D) (e : Regular E) (s : D ⊆ E) :
    Chain D E (Sweep D E) := by
  refine ⟨⟨0,le_rfl,by simp⟩,?_,fun _ h => ⟨h.base,h.top s,h.regular d e⟩,
    fun _ _ a b => a.chain b,fun _ h => sweep_exists d e s h⟩
  obtain ⟨r,hr⟩ := e.bd.subset_ball 0
  have hh := hr.trans (ball_subset_ball (le_max_right 0 r))
  exact ⟨max 0 r,le_max_left _ _,by grind⟩

variable {P Q : Set Space → Prop} {T : Set Space}

theorem Chain.join (a : Chain D E P) (b : Chain E T Q) :
    Chain D T (fun x => P x ∨ Q x) := by
  refine ⟨Or.inl a.left,Or.inr b.right,?_,?_,?_⟩
  · rintro x (h|h)
    · exact ⟨(a.range _ h).1,(a.range _ h).2.1.trans (b.range _ b.left).2.1,(a.range _ h).2.2⟩
    exact ⟨(a.range _ a.right).1.trans (b.range _ h).1,(b.range _ h).2⟩
  · rintro x y (hx|hx) (hy|hy)
    · exact a.total _ _ hx hy
    · exact Or.inl ((a.range _ hx).2.1.trans (b.range _ hy).1)
    · exact Or.inr ((a.range _ hy).2.1.trans (b.range _ hx).1)
    exact b.total _ _ hx hy
  intro r hr
  rcases le_total r (volume.real E) with h|h
  · obtain ⟨x,hx,e⟩ := a.onto r ⟨hr.1,h⟩
    exact ⟨x,Or.inl hx,e⟩
  obtain ⟨x,hx,e⟩ := b.onto r ⟨h,hr.2⟩
  exact ⟨x,Or.inr hx,e⟩

theorem Chain.ordered (c : Chain D E P) (a : P S) (b : P T)
    (lt : volume.real S < volume.real T) : S ⊆ T :=
  (c.total _ _ a b).resolve_right fun h =>
    lt.not_ge (measureReal_mono h (c.range _ a).2.2.bd.measure_lt_top.ne)

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
