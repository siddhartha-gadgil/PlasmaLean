/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphReferenceStack

/-! # Existence of the fixed reference stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl
open scoped Classical

namespace Persist.GraphMetric

/-- A small nonzero meridional current, together with two nested field tori in
the plasma, for the same pair of faces used by the pressure estimates. -/
def ReferenceInterior (i o : CurvedFace) (l μ τ : ℝ) : Prop :=
  (∀ φ, |meridional i.toTestFace.map (l • i.Y) φ / μ| ∈ Ioo 0 τ) ∧
  (∃ P : Poly, i.X = target P ∧ IsHarmonic P ∧ Seed.Fits P ∧ SmallInterior P ∧
    ∃ a : ℝ, 0 < a ∧ {x | Metric.infDist x mirrorAxis < a} ⊆ core i.R i.z) ∧
  (∃ T : Map3, range o.toTestFace.map = range T ∧
    ∀ φ, |meridional T (l • o.X) φ / μ| ∈ Ioo 0 τ) ∧
  ∃ (A h R z : ℝ → ℝ → ℝ) (ω ι : ℝ),
    Irrational ω ∧ Irrational ι ∧ closure (core A h) ⊆ core R z ∧
    core A h ⊂ core R z ∧ Disjoint (range (torusMap A h)) (range (torusMap R z)) ∧
    range (torusMap A h) ⊆ core i.R i.z ∧ range (torusMap R z) ⊆ core i.R i.z ∧
    ∀ E : Space → Space, let B := (core i.R i.z).piecewise (l • i.X) E
    FieldTorus B A h ω ∧ FieldTorus B R z ι

/-- A condition that can be imposed by choosing the return surface in
a sufficiently small neighbourhood of the already fixed first surface.
The required neighbourhood may depend on its field and amplitude. -/
def ByNarrowing (C : CurvedFace → CurvedFace → ℝ → Prop) : Prop :=
  ∀ (i : CurvedFace) (l : ℝ), i.Outward (core i.R i.z) → 0 < l →
    ∃ W : Set Space, IsOpen W ∧ range i.toTestFace.map ⊆ W ∧
      ∀ o : CurvedFace, closure (core o.R o.z) \ core i.R i.z ⊆ W → C i o l

theorem ByNarrowing.trivial : ByNarrowing (fun _ _ _ => True) :=
  fun _ _ _ _ => ⟨univ,isOpen_univ,subset_univ _,fun _ _ => True.intro⟩

/-- The cancelling construction supplies the same two oriented surfaces for
the jumps, the local vacuum data and the coercivity estimates. -/
theorem reference_stack_narrow {C : CurvedFace → CurvedFace → ℝ → Prop} (hc : ByNarrowing C)
    (μ p q τ M σ : ℝ) (hp : 0 < μ) (pq : q < p) (qh : 0 < q)
    (pt : 0 < τ) (ps : 0 < σ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      CoerciveShells i p q μ l o D σ ∧ C i o l ∧ ReferenceInterior i o l μ τ := by
  obtain ⟨P,ι,κ,η,R,z,S,w,a,b,δ,N,hh,fit,vac,ap,_,_,_,_,_,_,cores,small,_,_,⟨γ,pγ,mι⟩,_,inner,get⟩ :=
    cancelling_coercive_jumps (1/2) (by norm_num) (by norm_num)
  obtain ⟨A,h,ω,r,_,_,pr,_,mω,_,cl,_,strict,dis,sub,inc,fields⟩ := inner
  obtain ⟨l,pl,big,u,t,_,_,_,_,x,_,y,_,_,_,_,_,β,_,cur,F,_,vf,_,_,_,s,i,_,ix,iy,_,_,oi,ri,pi,ji,iper,_,nxt⟩ :=
    get μ p q τ M hp pq qh pt
  have ei : core i.R i.z = core S w := by unfold core; rw [← ri]; rfl
  obtain ⟨W,ow,iw,run⟩ := hc i l (by rwa [ei]) pl
  obtain ⟨_,ξ,v,_,_,_,irr,_,_,B,c,_,_,nest,_,_,seed,per,thin,V,sv,stack,_,o,D,ox,_,ro,eo,
    jo,oo,po,_,out,vo,zero,_,ctrl,near⟩ := (nxt σ ps W ow iw).exists
  obtain ⟨_,_,_,dom,_,vv,_⟩ := stack
  have d : Stress.StackDomains i.R i.z o.R o.z domain V D := by
    refine ⟨i.emb,o.emb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ei]; exact dom.oi
    · rw [eo]; exact dom.oo
    · rw [ei]; exact dom.ci
    · rw [eo]; exact dom.co
    · rw [ei,eo]; exact dom.nested
    · rw [ei]; exact dom.first
    · rw [ei,eo]; exact dom.middle
    · change range i.toTestFace.map ⊆ _
      rw [ri]; exact dom.inside
    · change range o.toTestFace.map ⊆ _
      rw [ro] at out ⊢
      exact subset_inter (dom.outside.trans inter_subset_left) out
  refine ⟨l,pl,big,i,o,domain,V,D,?_,ctrl,run o near,?_,?_,?_,?_⟩
  · refine ⟨pi,po,?_,oo,?_,?_,d,?_,?_,ox.trans iy.symm,vo,zero,ji,jo,torusMap B c,ξ,β,?_,irr,ro⟩
    · rw [ei]; exact oi
    · rw [ei,eo]; exact nest
    · rw [eo]; exact thin
    · rw [ix]; exact vac
    · rw [iy]; exact vf.mono vv.isOpen sv
    · rw [ox]; exact seed
  · exact fun φ => by rw [iper]; exact cur
  · refine ⟨P,ix,hh,fit,small,a,ap,?_⟩
    rw [ei]
    exact (cores 1 one_pos).inner.inner.trans (cores 1 one_pos).strict.subset
  · exact ⟨torusMap B c,ro,fun φ => by rw [ox,per]; exact cur⟩
  · refine ⟨A,h,R,z,ω,ι,retained_irrational (by positivity) mω,retained_irrational pγ mι,
      cl,strict,dis,?_,?_,?_⟩
    · rw [ei]; exact sub
    · rw [ei]; exact inc
    · rw [ei,ix]; exact fields l pl

/-- The cancelling construction supplies the same two oriented surfaces for
the jumps, the local vacuum data and the coercivity estimates. -/
theorem reference_stack (μ p q τ M σ : ℝ) (hp : 0 < μ) (pq : q < p) (qh : 0 < q)
    (pt : 0 < τ) (ps : 0 < σ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      CoerciveShells i p q μ l o D σ ∧ ReferenceInterior i o l μ τ := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,b,_,s⟩ :=
    reference_stack_narrow ByNarrowing.trivial μ p q τ M σ hp pq qh pt ps
  exact ⟨l,pl,big,i,o,U,V,D,r,b,s⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
