/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceOpen

/-! # Three-direction detection on the weak coil family -/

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


theorem active_weak (μ p q τ : ℝ) (hp : 0 < μ) (pq : q < p)
    (qh : 0 < q) (pt : 0 < τ) {C : CurvedFace → CurvedFace → ℝ → Prop}
    (hc : ByNarrowing C) {req : CoilRequirement} (hd : ByTracing μ p q C req) :
    WeakCoilFamily μ p q τ (Observed req) := by
  obtain ⟨l,pl,_,i,o,U,V,D,r,seen,selected,extra,P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ :=
    active_pulse hc μ p q τ 0 hp pq qh pt
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨E,close,derive⟩ := hd pl r selected cp inside
  have both : NearTraces i o ({t : TraceTuple |
      TraceGap (evaluated t.2.1) (evaluated t.2.2.1) c ∧
      TraceGap (evaluated t.2.2.2.1) (evaluated t.2.2.2.2) c} ∩ (E ∩ {t | Active (evaluated t.2.2.2.1) (evaluated t.2.2.2.2)})) :=
    fun A B G F a b g f => inter_mem (near A B G F a b g f) (inter_mem (close A B G F a b g f)
      (active_near i o seen A B G F a b g f))
  have off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    have h : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
      rw [i.closure_core_eq r.oi]
      exact subset_union_right
    exact disjoint_left.mpr fun _ m => pathComponentIn_subset (r.nest (h m))
  have faces : IsCompact (range i.toTestFace.map ∪ range o.toTestFace.map) :=
    i.emb.periodicTorus.isCompact_range_torusMap.union o.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨R,_,ball⟩ := faces.isBounded.subset_ball_lt 0 0
  obtain ⟨N,m,ok,coils⟩ := go 0 univ univ_mem _ both (Metric.ball 0 R)ᶜ isOpen_ball.isClosed_compl
    (disjoint_left.mpr fun _ h g => h (ball (.inl g)))
    (disjoint_left.mpr fun _ h g => h (ball (.inr g))) ∅ isCompact_empty (empty_subset _) 0 1 one_pos
  refine ⟨l,P,u₁,u₂,K,pl,hh,fit,cp,i,o,⟨U,V,D,r⟩,off,c,pc,N,m,ok,?_⟩
  filter_upwards [coils,self_mem_nhdsWithin] with ρ h pos
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,G,F,⟨e,trace,act⟩,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  obtain ⟨fr₁,fr₂⟩ := moved_frames i o r.pi r.po v inn outer pl pc e.1 e.2 vac' away eq
  obtain ⟨Ψ,reg,fixed,axis,mi,mo,ei,eo⟩ := moved
  have ci : circle 0 ∈ core i.R i.z := by
    rw [← ei,← axis] at ctr
    obtain ⟨a,ha,eq⟩ := ctr
    exact Ψ.injective eq ▸ ha
  obtain ⟨Λ,plam,lower⟩ := GraphMetric.action_lower v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  have high := ideal_high_moved v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  obtain ⟨L,C₀,_,bound⟩ := action_garding v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
    hp (qh.trans pq).le qh.le
  obtain ⟨cj,cl⟩ := moved_jumps v reg mi mo vac' away
  have hc := vac'.contDiffOn.continuousOn.mono away
  have resp : ExteriorResponse v (volumeField μ (totalCurrent m ρ b))
      (movedNormal Ψ i) (movedNormal Ψ o) μ p q := by
    intro k W cw po
    obtain ⟨Y,t⟩ := exterior_frozen v reg r ci mo eo vac' away eq cw po
    obtain ⟨Z,z,minimal⟩ := t.reduce
    exact ⟨Z,z,fun Y e h V γ => minimal Y e _ _ h V W μ γ p q hp⟩
  exact ⟨b,pos,nz.1,pv,_,_,_,_,_,v,eq,e.1,e.2,g₁,g₂,fr₁,fr₂,⟨Ψ,reg,⟨R,fixed⟩,axis,mi,mo,ei,eo,resp,high,
      ⟨Λ,plam,lower,Dilation.control v _ _ _ μ p q plam.le lower⟩,
      hc,L,weak_evolution v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
        hp (qh.trans pq).le qh.le hc,
      Dilation.galerkin v _ _ _ μ p q hc
        (fun _ _ => arbitrary_height v reg r ci mi mo eo vac' away eq hc)
        (fun _ pl => Dilation.kinetic_trace_moved v _ _ _ hc pl r.oi r.oo mi mo ei eo)
        cj cl,fun γ hγ => exact_reduction v _ _ _ μ γ p q hc L cj cl (bound γ hγ)⟩,
    bal,mer,zero,strong,pair.protected_pair coreVac,pair,pair.spatial,coreVac,
    fun _ cp' sub => ⟨Flights.window coreVac cp' sub,Flights.thermal_window (Flights.interior_window coreVac cp' sub)⟩,spatial_family pos ok clear dis nz.2.1 pv bal,
    derive v _ trace inn outer ⟨pl,ctr,⟨_,vac',away,eq⟩,ji,jo⟩,act⟩

end Signal

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
