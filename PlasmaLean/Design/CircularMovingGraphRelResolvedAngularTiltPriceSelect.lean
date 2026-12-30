/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceReference

/-! # Retaining the span condition through winding and pulse selection -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
open CoilControl
open scoped Classical
open Matched.Resolved.Onset.Sensor.Collar


open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

open Frequency

open Stress Fields.CylAlgebra

open TraceProduct


namespace Signal


theorem active_winding {C : CurvedFace → CurvedFace → ℝ → Prop}
    (hc : ByNarrowing C) (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      Sees o ∧ C i o l ∧ ReferenceInterior i o l μ τ ∧
      WindingSupply μ p q τ l i o := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,ctrl,seen,selected,extra⟩ :=
    active_reference hc μ p q τ M 1 hp pq qh pt one_pos
  obtain ⟨K,H,I,a,s,O,cp,inside,ch,ma,base,vh,ho,out,cs,radius,thin,sc,vac,inc⟩ :=
    reference_exterior o r.oo r.po r.thin (r.unscaled_vac pl)
      (r.dom.outside.trans inter_subset_right) (r.unscaled_period pl) ctrl
  refine ⟨l,pl,big,i,o,U,V,D,r,seen,selected,extra,K,I,cp,inside,
    fun x hx => thin x (subset_closure (inc hx)),⟨O,inc.trans (subset_closure.trans sc),vac⟩,?_⟩
  intro inst n W nw E near Z cz zi zo
  let P : Set TraceTuple := {x | ∀ (T : Map3) (G : Space → Space),
    T = i.chart (synthesis 19 x.1.1) →
    (∀ q, G (T q) = l • evaluated x.2.2.1 q) →
    ∀ v, |Stress.meridional T G v / μ| ∈ Ioo 0 τ}
  have good : NearTraces i o (E ∩ P) := by
    intro A B C D ha hb hc hd
    apply inter_mem (near A B C D ha hb hc hd)
    exact current_persistence i r.pi (x₀ := ((0,A,B,C,D) : TraceTuple))
      (H := fun x => x.1.1) (B := fun x => x.2.2.1)
      continuousAt_fst.fst continuousAt_snd.snd.fst rfl hb extra.1
  have motion := r.graph_motion cz zi zo
  have cancel := exterior_cancellation o r.oo r.po r.dom.co r.thin inside
  let f := fun w : (SurfacePair × ℝ) × Jet K n => w.1.1
  have ct : Tendsto f (𝓝 (0,l • jet K n I)) (𝓝 0) := continuous_fst.fst.tendsto _
  have both := ct.eventually (motion.and ((continuous_snd.tendsto (0 : SurfacePair)).eventually cancel))
  obtain ⟨N,m,ok,go⟩ := r.realize hp pl inside ch a ma base vh ho s out cs radius thin sc vac inc
    (inter_mem nw both) good
  refine ⟨N,m,ok,?_⟩
  filter_upwards [go] with ρ h
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,⟨e,pr⟩,
    ji,jo,v,inn,outer,bal⟩ := h
  obtain ⟨nw',⟨Ψ,reg,fixed,axis,fi,fo⟩,zero⟩ := w
  have i' (u) : Ψ (i.toTestFace.map u) = Forms.torusMap v.R v.z u := by rw [inn]; exact fi u
  have o' (u) : Ψ (o.toTestFace.map u) = Forms.torusMap v.S v.w u := by rw [outer]; exact fo u
  exact ⟨clear,dis,b,x,y,t,z,nw',dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,
    ji,jo,v,inn,outer,pr _ _ inn v.trace₂,
    zero v.dom.outer outer (vac'.mono isOpen_interior (interior_subset.trans away)) v.correction,
    ⟨Ψ,reg,fixed,axis,i',o',(carry_graph_core i Ψ axis i').1,(carry_graph_core o Ψ axis o').1⟩,bal⟩

theorem active_pulse {C : CurvedFace → CurvedFace → ℝ → Prop}
    (hc : ByNarrowing C) (μ p q τ M : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ p q U V D ∧
      Sees o ∧ C i o l ∧ ReferenceInterior i o l μ τ ∧
      PulseSupply μ p q τ l i o := by
  obtain ⟨l,pl,big,i,o,U,V,D,r,seen,selected,extra,K,I,cp,inside,thin,vac,go⟩ :=
    active_winding hc μ p q τ M hp pq qh pt
  obtain ⟨P,hx,hh,fit,sm,a,pa,sub⟩ := extra.2.1
  obtain ⟨H,u₁,u₂,r₁,r₂,δ,ch,sh,ax,s₁,s₂,sep,inc,nest,strict,out,pr,ri,ps,so,pδ,dyn⟩ :=
    interior_physical sm hh fit pa pl sub
  refine ⟨l,pl,big,i,o,U,V,D,r,seen,selected,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,?_⟩
  intro inst n W nw E near Z cz zi zo S cs ss k ε pe
  obtain ⟨T,L,ct,st,openL,acc⟩ :=
    r.prepare_core (cs.union ch) (union_subset ss sh)
      k (lt_min pe (lt_min pδ (show 0 < l/4 by positivity)))
  have ti : Disjoint T (range i.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (st h)
  have to' : Disjoint T (range o.toTestFace.map) :=
    disjoint_left.mpr fun _ h => pathComponentIn_subset (r.nest (subset_closure (st h)))
  have both : NearTraces i o (E ∩ L) :=
    fun _ _ _ _ a b c d => inter_mem (near _ _ _ _ a b c d) (openL _ _ _ _ a b c d)
  obtain ⟨N,m,ok,coils⟩ := go n W nw _ both (Z ∪ T) (cz.union ct.isClosed)
    (disjoint_union_left.mpr ⟨zi,ti⟩) (disjoint_union_left.mpr ⟨zo,to'⟩)
  refine ⟨N,m,ok,?_⟩
  filter_upwards [coils] with ρ h
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,⟨e,ne⟩,
    ji,jo,v,inn,outer,mer,zero,⟨Ψ,reg,fixed,axis,fi,fo,mi,mo⟩,bal⟩ := h
  obtain ⟨sc,vf,h₁,h₂⟩ := acc _ ne v reg (fixed.mono subset_union_right) fi mi inn
  rw [hx] at h₁ h₂
  obtain ⟨di,do',hi,ho,wi,wo,e₀,e₁,e₂,p₀,lt₁,lt₂,unit,tube,ci,co⟩ := dyn vf (subset_union_right.trans sc) (fun y m =>
    ⟨(lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr m)).1).2).1,(lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr m)).2).2).1⟩)
  refine ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,C,F,e,ji,jo,v,
    inn,outer,mer,zero,⟨Ψ,reg,fixed.mono subset_union_left,axis,fi,fo,mi,mo⟩,
    sc,vf,⟨?_,?_⟩,di,do',hi,ho,?_,fun _ h => v.realized_flow _ h,?_,?_,?_,?_,bal⟩
  · exact fun y m => ⟨(lt_min_iff.mp (h₁ y m).1).1,(lt_min_iff.mp (h₁ y m).2).1⟩
  · exact fun j hj y m => (lt_min_iff.mp (h₂ j hj y m)).1
  · rw [← mi]
    refine ⟨circle 0,sub ?_,axis⟩
    have m : circle 0 ∈ mirrorAxis := ⟨0,⟨by linarith [pi_pos],pi_pos.le⟩,rfl⟩
    simpa [infDist_zero_of_mem m] using pa
  · exact core_strength fit pl v _ (fun _ m => sc (.inr (ax m)))
      (fun y m => (lt_min_iff.mp (lt_min_iff.mp (h₁ y (.inr (ax m))).1).2).2)
  · obtain ⟨_,_,_,_,yi,ii,ai⟩ := wi
    obtain ⟨_,_,_,_,yo,io,ao⟩ := wo
    exact (u₁.thermal_pair v _ u₂ pl (s₁.trans (subset_union_right.trans sc))
      (s₂.trans (subset_union_right.trans sc)) p₀ lt₁ lt₂ unit ci co di do' yi ii yo io
      vf (tube.trans (subset_union_right.trans sc)) ai ao).pulse
  · exact fun _ pg => v.bulk_stability _ hp pg (qh.trans pq).le qh.le
  · intro L pos JL
    have j : JL = L • totalCurrent m ρ b := scale_amplitudes m ρ L b
    have vol : volumeField μ JL = L • volumeField μ (totalCurrent m ρ b) := by
      rw [j,scale_volume]
    refine ⟨j,bounded_winding m clear _ _,?_,vol,vol.symm ▸ vac'.smul L,scale_equilibrium bal L⟩
    rw [j]
    ext x
    simp [Function.mem_support,pos.ne']

end Signal

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
