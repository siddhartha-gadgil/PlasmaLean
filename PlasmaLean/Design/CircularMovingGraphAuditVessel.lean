/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditActual

/-! # Choosing the vessel before the winding -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace


private theorem kept {W : Set Space} {Ψ : Space ≃ₜ Space}
    (fix : EqOn Ψ id Wᶜ) : Ψ '' W = W := by
  ext x
  obtain ⟨z,rfl⟩ := Ψ.surjective x
  rw [Ψ.injective.mem_set_image]
  constructor
  · intro hz
    by_contra h
    have e : Ψ (Ψ z) = Ψ z := fix h
    exact h ((Ψ.injective e).symm ▸ hz)
  · intro h
    by_contra hz
    have e : Ψ z = z := fix hz
    exact hz (e ▸ h)

private theorem near_join {i o : CurvedFace} {E F : Set TraceTuple}
    (a : NearTraces i o E) (b : NearTraces i o F) : NearTraces i o (E ∩ F) :=
  fun A B C D f g h k => inter_mem (a A B C D f g h k) (b A B C D f g h k)

/-- A fixed reference stack and a fixed vessel work for every corrected
field in this one open set of two heights and four traces. -/
def WallNeighbourhood (i o : CurvedFace) (l μ p q b C : ℝ)
    (U V D K W : Set Space) (E : Set TraceTuple) :=
  ∀ {j : Jet K 0} {x y : ScalarModes} {A B G F : VectorModes}
    (v : TraceVacuum l j (evaluated A) (evaluated B) (evaluated G) (evaluated F))
    (H : Space → Space),
    ((x,y),A,B,G,F) ∈ E →
    torusMap v.R v.z = i.chart (synthesis 19 x) →
    torusMap v.S v.w = o.chart (synthesis 19 y) →
    AtPressure μ p q v H →
    ∃ Ψ, WallData v H μ p q b i o U V D W Ψ C ∧
      (∃ L : Set Space, IsCompact L ∧ L ⊆ W ∧ EqOn Ψ id Lᶜ) ∧
      ((∃ c, 0 < c ∧
        TraceGap (v.F ∘ torusMap v.R v.z) (v.G ∘ torusMap v.R v.z) c ∧
        TraceGap (v.G ∘ torusMap v.S v.w) ((H+v.correction.Y) ∘ torusMap v.S v.w) c) →
        WallLowerL2 v H i o Ψ W C)

theorem fixed_wall_input {μ p q b : ℝ} (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pb : 0 < b) :
    ∃ M : CurvedFace → ℝ → ℝ, ByNarrowing (WallGap M) ∧
    ∀ {i o : CurvedFace} {l : ℝ} {U V D K : Set Space},
      ReferenceStack i o l μ p q U V D → WallGap M i o l → IsCompact K →
      closure (core o.R o.z) ⊆ interior K →
      ∃ (W : Set Space) (a δ C : ℝ) (E : Set TraceTuple),
        a ∈ Ioo 0 b ∧ W = thickening a (closure (core o.R o.z)) ∧ WallBuffer o K W ∧
        0 < δ ∧ 0 < C ∧ StableLoads M i o l W δ C ∧
        ReferenceBounds i l (M i l) ∧ ReferenceBounds o l (M o l) ∧
        NearTraces i o E ∧ WallNeighbourhood i o l μ p q b C U V D K W E := by
  obtain ⟨M,pm,atRef,weight⟩ := strict_weights
  refine ⟨M,narrow_wall M (fun i l _ => pm i l),?_⟩
  intro i o l U V D K r gap cp inc
  obtain ⟨W,a,δ,J,pa,eq,u,pδ,pj,stable⟩ := gap.buffer r cp inc pb
  have inside : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ u.gap
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have side : range i.toTestFace.map ⊆ W := by
    apply Subset.trans _ (r.nest.trans (subset_closure.trans u.gap))
    rw [i.closure_core_eq r.oi]
    exact subset_union_right
  obtain ⟨T,L,cL,off,ct,out,move⟩ := r.wall_motion u.op.isClosed_compl
    (disjoint_left.mpr fun _ x y => x (side y)) (disjoint_left.mpr fun _ x y => x (inside y))
    (show (1:ℝ) < 2 by norm_num)
  have near := weight i o l r.oi r.oo r.nest T ct
  have small := wall_small i o l T ct pδ
  let right := fun z : TraceTuple => ∃ Ψ : Space ≃ₜ Space, RegularMove Ψ ∧
    (∀ y, Ψ y = y + T z.1 y) ∧
    (∀ y, |(fderiv ℝ Ψ y).det| * ‖(fderiv ℝ Ψ y).inverse‖^2 ≤ 2) ∧
    EqOn Ψ id Wᶜ ∧ Ψ (circle 0) = circle 0 ∧
    (∀ q, Ψ (i.toTestFace.map q) = i.chart (synthesis 19 z.1.1) q) ∧
    (∀ q, Ψ (o.toTestFace.map q) = o.chart (synthesis 19 z.1.2) q) ∧
    Ψ '' core i.R i.z = core (i.movedR 19 z.1.1) (i.movedZ 19 z.1.1) ∧
    Ψ '' core o.R o.z = core (o.movedR 19 z.1.2) (o.movedZ 19 z.1.2)

  have lift : NearTraces i o {z | right z} := by
    intro A B C F _ _ _ _
    exact (continuous_fst.tendsto ((0,A,B,C,F) : TraceTuple)).eventually move
  refine ⟨W,a,δ,J,_,pa,eq,u,pδ,pj,stable,atRef i l r.pi,atRef o l r.po,
    near_join (near_join near small) lift,?_⟩
  rintro j x y A B G F v H ⟨⟨curv,tiny⟩,Ψ,reg,mov,dist,fix,axis,m1,m2,_,_⟩ fi fo
    pr
  obtain ⟨_,ctr,⟨Ω,vac,sub,ej⟩,_⟩ := id pr
  have mi : movedPoint Ψ i = torusMap v.R v.z := by rw [fi]; exact funext m1
  have mo : movedPoint Ψ o = torusMap v.S v.w := by rw [fo]; exact funext m2
  have ei := (carry_graph_core i Ψ axis (congrFun mi)).1
  have eo := (carry_graph_core o Ψ axis (congrFun mo)).1
  have ci : circle 0 ∈ core i.R i.z := by
    rw [← ei,← axis] at ctr
    obtain ⟨a,ha,eq'⟩ := ctr
    exact Ψ.injective eq' ▸ ha
  have ew := kept fix
  have sw : closure (core v.S v.w) ⊆ W := by
    rw [← eo,← Ψ.image_closure]
    exact (image_mono u.gap).trans ew.subset
  have low := StableLoads.lower v stable r u reg dist mi mo ei eo ew vac sub ej (tiny Ψ reg mov)
    (T := T) (z := (x,y)) mov curv
  refine ⟨Ψ,⟨pr,r,ci,u,⟨a,pa,eq⟩,reg,fix,ew,mi,mo,ei,eo,sw,pj,low,
    wall_stable v hp (qh.trans pq).le qh.le r ci u reg mi mo ei eo sw vac sub ej pj low⟩,
    ⟨L,cL,?_,?_⟩,StableLoads.lowerL2 v stable r u reg dist mi mo ei eo ew vac sub ej
      (tiny Ψ reg mov) (T := T) (z := (x,y)) mov curv⟩
  · exact fun _ m => by_contra fun n => disjoint_left.mp off n m
  intro y hy
  rw [mov,out _ y hy,add_zero]
  rfl

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
