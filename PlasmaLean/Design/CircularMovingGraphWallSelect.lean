/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSign

/-! # Selecting the winding under the corrected fixed-wall estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Forms Vacuum Frequency
open scoped ContDiff

/-- A single common lift from the two reference faces, with a wall
outside the moved plasma that stays inside the coil-free region. -/
def Conducting (μ p q b : ℝ) : CoilRequirement :=
  fun {K} {l} {_j} {_A _B _G _F} v H =>
    ∃ (i o : CurvedFace) (U V D W : Set Space) (Ψ : Space ≃ₜ Space) (C : ℝ),
      ReferenceStack i o l μ p q U V D ∧ circle 0 ∈ core i.R i.z ∧
      WallBuffer o K W ∧ (∃ a ∈ Ioo 0 b, W = thickening a (closure (core o.R o.z))) ∧
      RegularMove Ψ ∧ EqOn Ψ id Wᶜ ∧ Ψ '' W = W ∧
      movedPoint Ψ i = torusMap v.R v.z ∧ movedPoint Ψ o = torusMap v.S v.w ∧
      Ψ '' core i.R i.z = core v.R v.z ∧ Ψ '' core o.R o.z = core v.S v.w ∧
      closure (core v.S v.w) ⊆ W ∧ 0 < C ∧ WallLower v H i o Ψ W C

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

/-- The open conditions needed for the fixed-wall sign can be selected
for any positive upper limit on the reference wall gap. -/
theorem conducting_choice (μ p q : ℝ) {b : ℝ} (pb : 0 < b) :
    ∃ C : CurvedFace → CurvedFace → ℝ → Prop, ByNarrowing C ∧
      ByTracing μ p q C (Conducting μ p q b) := by
  obtain ⟨M,pm,weight⟩ := curvature_weights
  refine ⟨WallGap M,narrow_wall M (fun i l _ => pm i l),?_⟩
  intro i o l U V D K _ r gap cp inc
  obtain ⟨W,a,δ,J,pa,eq,u,pδ,pj,stable⟩ := gap.buffer r cp inc pb
  have inside : range o.toTestFace.map ⊆ W := by
    apply Subset.trans _ u.gap
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  have side : range i.toTestFace.map ⊆ W := by
    apply Subset.trans _ (r.nest.trans (subset_closure.trans u.gap))
    rw [i.closure_core_eq r.oi]
    exact subset_union_right
  obtain ⟨T,_,_,_,ct,_,move⟩ := r.wall_motion u.op.isClosed_compl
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
  refine ⟨_,near_join (near_join near small) lift,?_⟩
  rintro j x y A B G F v H ⟨⟨curv,tiny⟩,Ψ,reg,mov,dist,fix,axis,m1,m2,_,_⟩ fi fo
    ⟨_,ctr,⟨Ω,vac,sub,ej⟩,_⟩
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
  refine ⟨i,o,U,V,D,W,Ψ,J,r,ci,u,⟨a,pa,eq⟩,reg,fix,ew,mi,mo,ei,eo,sw,pj,?_⟩
  exact StableLoads.lower v stable r u reg dist mi mo ei eo ew vac sub ej (tiny Ψ reg mov)
    (T := T) (z := (x,y)) mov curv

/-- The same winding realizes the homogeneous retention model and the
two-height estimate with a stationary conducting wall. -/
theorem conducting_retained (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    WithRetention μ τ (fun v H => Conducting μ 480652.9902 432587.69118 b v H ∧
      AtPressure μ 480652.9902 432587.69118 v H) := by
  obtain ⟨C,hc,hd⟩ := conducting_choice μ 480652.9902 432587.69118 pb
  exact coil_retained_select μ τ hp pt hc
    (hd.and_pressure (extra := AtPressure μ 480652.9902 432587.69118) (fun _ _ h => h))

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
