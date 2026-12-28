/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPreserve

/-! # Weak coil selection retaining reference geometry and amplitude -/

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


namespace Persist.GraphMetric.Conduction
open scoped NNReal
open CurvedFace Frequency CoilControl.SmoothBoundary AmbientShift Fields.CylAlgebra TraceProduct
open scoped RealInnerProductSpace ContDiff

open Metric

variable {i o : CurvedFace} {μ p q τ l : ℝ} {U V D : Set Space}

/-- Supply from an already chosen reference stack. This keeps the choice
of amplitude and parametrized covers through the existence proof. -/
theorem winding_from_stack (hp : 0 < μ) (pl : 0 < l)
    (r : ReferenceStack i o l μ p q U V D) (ctrl : CoerciveShells i p q μ l o D 1)
    (extra : ReferenceInterior i o l μ τ) : WindingSupply μ p q τ l i o := by
  obtain ⟨K,H,I,a,s,O,cp,inside,ch,ma,base,vh,ho,out,cs,radius,thin,sc,vac,inc⟩ :=
    reference_exterior o r.oo r.po r.thin (r.unscaled_vac pl)
      (r.dom.outside.trans inter_subset_right) (r.unscaled_period pl) ctrl
  refine ⟨K,I,cp,inside,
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

theorem pulse_from_stack (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pl : 0 < l)
    (r : ReferenceStack i o l μ p q U V D) (ctrl : CoerciveShells i p q μ l o D 1)
    (extra : ReferenceInterior i o l μ τ) : PulseSupply μ p q τ l i o := by
  obtain ⟨K,I,cp,inside,thin,vac,go⟩ := winding_from_stack hp pl r ctrl extra
  obtain ⟨P,hx,hh,fit,sm,a,pa,sub⟩ := extra.2.1
  obtain ⟨H,u₁,u₂,r₁,r₂,δ,ch,sh,ax,s₁,s₂,sep,inc,nest,strict,out,pr,ri,ps,so,pδ,dyn⟩ :=
    interior_physical sm hh fit pa pl sub
  refine ⟨P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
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

/-- Arbitrary trace selection on the fixed stack. -/
theorem weak_from_stack {C : CurvedFace → CurvedFace → ℝ → Prop} {req : CoilRequirement}
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pl : 0 < l)
    (r : ReferenceStack i o l μ p q U V D) (ctrl : CoerciveShells i p q μ l o D 1)
    (extra : ReferenceInterior i o l μ τ) (selected : C i o l) (hd : ByTracing μ p q C req) :
    WeakCoilFamily μ p q τ req := by
  obtain ⟨P,hx,hh,fit,H,u₁,u₂,r₁,r₂,ch,sh,s₁,s₂,sep,inc,nest,
    strict,out,pr,ri,ps,so,K,I,cp,inside,thin,vac,go⟩ := pulse_from_stack hp pq qh pl r ctrl extra
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp cp
  obtain ⟨c,pc,near⟩ := near_trace_gap i o
  obtain ⟨E,close,derive⟩ := hd pl r selected cp inside
  have both : NearTraces i o ({t : TraceTuple |
      TraceGap (evaluated t.2.1) (evaluated t.2.2.1) c ∧
      TraceGap (evaluated t.2.2.2.1) (evaluated t.2.2.2.2) c} ∩ E) :=
    fun A B G F a b g f => inter_mem (near A B G F a b g f) (close A B G F a b g f)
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
  obtain ⟨clear,dis,b,x,y,t,z,w,dens,nz,pv,bnd,cp',away,supp,vac',eq,A,B,G,F,⟨e,trace⟩,
    ji,jo,v,inn,outer,mer,zero,moved,sc,vf,acc,d₁,d₂,f₁,f₂,ctr,flow,strong,pair,_,_,bal⟩ := h
  have coreVac := v.vacuum_field_core (volumeField μ (totalCurrent m ρ b)) vf
  obtain ⟨g₁,g₂⟩ := physical_gaps v pl e.1 e.2 vac' away eq
  obtain ⟨fr₁,fr₂⟩ := moved_frames i o r.pi r.po v inn outer pl pc e.1 e.2 vac' away eq
  obtain ⟨Ψ,reg,fixed,axis,mi,mo,ei,eo⟩ := moved
  have ci : circle 0 ∈ core i.R i.z := by
    rw [← ei,← axis] at ctr
    obtain ⟨a,ha,eq⟩ := ctr
    exact Ψ.injective eq ▸ ha
  obtain ⟨Λ,plam,lower⟩ := action_lower v reg r ci mi mo ei eo fixed off vac' away fr₁ fr₂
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
    derive v _ trace inn outer ⟨pl,ctr,⟨_,vac',away,eq⟩,ji,jo⟩⟩

/-- The covers and clearances are uniform in the requested field amplitude.
For each minimum amplitude there is a finite-mount family, with all the
usual fixed-wall requirements selectable at the same time. -/
theorem covered_coils {C : CurvedFace → CurvedFace → ℝ → Prop} {req : CoilRequirement}
    (hp : 0 < μ) (pq : q < p) (qh : 0 < q) (pt : 0 < τ)
    (hc : ByNarrowing C) (hd : ByTracing μ p q C req) :
    ∃ (K : ℝ≥0) (ρ : ℝ), 0 < ρ ∧ ∀ M : ℝ, WeakCoilFamily μ p q τ
      (fun {_} {l} {_} {_ _ _ _} v H => req v H ∧ Shape K ρ v H ∧ M < l) := by
  obtain ⟨K,ρ,pρ,supply⟩ := reference_cover hc μ p q τ 1 hp pq qh pt one_pos
  refine ⟨K,ρ,pρ,?_⟩
  intro M
  obtain ⟨l,pl,large,i,o,U,V,D,r,ctrl,c,extra,cov⟩ := supply M
  exact weak_from_stack hp pq qh pl r ctrl extra ⟨c,cov,large⟩ (trace_shape hd K pρ M)

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
