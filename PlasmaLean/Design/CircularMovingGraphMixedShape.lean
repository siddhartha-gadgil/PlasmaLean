/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedIncrease

/-! # Second Cartesian derivatives of all three weak shape fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift


open scoped ContDiff

variable {U K : Set Space} {P Q R : AmbientShift} {v w z : gradientSpace U}
  (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
  (inq : ∀ t, Q.move t '' U = U)


variable {n : ℕ} {V : Set Space}


open GraphMetric

/-- Cartesian H² on a fixed collar by differentiating the weak orbit equation. -/
theorem vectorH_two (ck : IsCompact K)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,P.angularNormal Q x⟫ ≠ 0)
    (comm : ∀ t u x, P.move t (Q.move u x) = Q.move u (P.move t x))
    {work : (Space → Space) → ℝ} (h : RegularField n U work v) (hn : 2 ≤ n)
    (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U) :
    VectorH (U ∩ K) 2 v := by
  have hp := orbitJet_rate inv h hn
  have hq := orbitJet_rate inq h hn
  have reg := vectorH_succ mu inv inq ck nz h.div hp hq
    (vectorH_zero _ _) (vectorH_zero _ _) (vectorH_zero _ _)
  have self (S : AmbientShift) (t u : ℝ) (x : Space) :
      S.move t (S.move u x) = S.move u (S.move t x) := by
    rw [← S.add,← S.add,add_comm]
  have wp := orbitJet_H1 mu inv inq ck nz inv (self P) comm h hn reg
  have wq := orbitJet_H1 mu inv inq ck nz inq (fun t u x => (comm u t x).symm)
    (self Q) h hn reg
  exact vectorH_succ mu inv inq ck nz h.div hp hq reg wp wq

end AmbientShift

namespace GraphMetric

open AmbientShift PhaseData

variable {U : Set Space} {n : ℕ} {work : (Space → Space) → ℝ}
  {v : gradientSpace U} {i o : CurvedFace}

/-- Each Cartesian component admits L² weak derivatives through order m on a
single compact neighborhood of the given face, including the boundary. -/
def NearH (m : ℕ) (U : Set Space) (v : gradientSpace U) (i : CurvedFace) :=
  ∃ K : Set Space, IsCompact K ∧ range i.toTestFace.map ⊆ interior K ∧ VectorH (U ∩ K) m v

theorem RegularField.near_two (h : RegularField n U work v) (hn : 2 ≤ n) (mu : MeasurableSet U)
    {P Q : AmbientShift} (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (comm : ∀ t u x, P.move t (Q.move u x) = Q.move u (P.move t x))
    (inv : ∀ s, P.move s '' U = U) (inq : ∀ s, Q.move s '' U = U) :
    NearH 2 U v i := by
  let D : ℝ →ₗ[ℝ] (Space → Space) := 0
  obtain ⟨K,ck,inc,b⟩ := frame_near D isCompact_empty (by simp [D,contDiff_const])
    (by simp [D]) hp hq
  have nx := b.self_of_nhds
  simp only [metric_zero,ContinuousLinearMap.id_apply] at nx
  exact ⟨K,ck,inc,vectorH_two ck (fun x hx => (nx x hx).ne') comm h hn mu inv inq⟩

/-- All four one-sided estimates hold for the original weak shape fields.
The shift on one face of the shell can be chosen fixed on the other face. -/
theorem WeakShape.near_two {f g : Plane → ℝ} (h : WeakShape n i o f g) (hn : 2 ≤ n)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    NearH 2 _ h.innerSide i ∧ NearH 2 _ h.shell i ∧
    NearH 2 _ h.shell o ∧ NearH 2 _ h.outside o := by
  have cl (j : CurvedFace) : IsClosed (range j.toTestFace.map) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨P,Q,p,q,c,po,qo⟩ := i.commuting_shifts (cl o) off.symm
  obtain ⟨R,S,r,s,d,ri,si⟩ := o.commuting_shifts (cl i) off
  have tr {A : AmbientShift} {j : CurvedFace}
      (fix : ∀ t x, x ∈ range j.toTestFace.map → A.move t x = x) : A.Translates j 0 := by
    intro t a
    simp [fix t _ (mem_range_self a)]
  have m (j : CurvedFace) : MeasurableSet (core j.R j.z) :=
    ((cl j).isOpen_compl.pathComponentIn _).measurableSet
  have mi := m i
  have mm := (m o).diff mi
  have mo := (m o).compl
  exact ⟨h.innerData.near_two hn mi p q c p.core_image q.core_image,
    h.shellData.near_two hn mm p q c (p.shell_image (tr po)) (q.shell_image (tr qo)),
    h.shellData.near_two hn mm r s d ((tr ri).shell_image r) ((tr si).shell_image s),
    h.outerData.near_two hn mo r s d r.exterior_image s.exterior_image⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
