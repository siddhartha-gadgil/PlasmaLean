/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceGap

/-! # Joint selection of an observable outer current and coercive reference stack -/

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
namespace Signal
set_option maxHeartbeats 2400000


theorem active_reference {C : CurvedFace → CurvedFace → ℝ → Prop} (hc : ByNarrowing C)
    (μ P Q τ M σ : ℝ) (pm : 0 < μ) (pq : Q < P) (qh : 0 < Q)
    (pt : 0 < τ) (ps : 0 < σ) :
    ∃ l : ℝ, 0 < l ∧ M < l ∧ ∃ i o U V D, ReferenceStack i o l μ P Q U V D ∧
      CoerciveShells i P Q μ l o D σ ∧ Sees o ∧ C i o l ∧ ReferenceInterior i o l μ τ := by
  obtain ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,hp,vac,ap,pη,pδ,pN,i,o,pair,cores,interior,width,ar,freq,ak,get⟩ :=
    cancelling_return_construction (1/2) (by norm_num) (by norm_num)
  obtain ⟨L,pos,large,u,t,pu,lt,scale,tot,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,sv,vv,bv,zero,per,⟨r,pr,trace,val⟩,gap,sol⟩ := get μ P Q 0 τ M pm pq qh pt
  have ix := retained_irrational pη mx
  have dom : range (torusMap S w) ⊆ domain := fun _ hv => o.in_domain hv
  have fi := inner_frame o ak dom trace val gap
  have ax : AnalyticOnNhd ℝ (target p ∘ torusMap S w) univ :=
    fun q hq => (target_analytic p (dom (mem_range_self q))).comp (ak q hq)
  obtain ⟨f,hx,hy,hw,hl,hr,rad,⟨matched,meq⟩⟩ := matched_face o.2.2.2.2.1 ak ax trace pr ix val fi
  have co := (cores 1 one_pos).outer
  obtain ⟨face,eq,side⟩ := f.oriented o.2.2.2.2.1 hr co.connected.nonempty co.compact
  have e := congrArg ClockFace.toTestFace eq
  have hx' := (congrArg TestFace.X e).trans hx
  have hy' := (congrArg TestFace.Y e).trans hy
  have hr' : range face.toTestFace.map = range (torusMap S w) := by rwa [e]
  have positive : ∀ a u, 0 < face.R a u := by
    rw [e]
    exact rad (o.2.1 1 one_pos).R_pos
  have ej : core face.R face.z = core S w := by unfold core; rw [← hr']; rfl
  have oj : face.Outward (core face.R face.z) := by rwa [ej]
  obtain ⟨O,op,sub,ctrl⟩ := face.inner_estimate oj (lt_min (half_pos ps) (by norm_num : (0:ℝ)<1/4))
  rw [hr'] at sub
  have ph := qh.trans pq
  let D := {y : Space | Metric.infDist y mirrorAxis < 1}
  have od : IsOpen D := isOpen_lt (continuous_infDist_pt _) continuous_const
  have cd : closure (core S w) ⊆ D := by
    have c : closure (core S w) ⊆ {y | Metric.infDist y mirrorAxis ≤ (1/2:ℝ)} :=
      closure_minimal (fun _ hy => (show Metric.infDist _ mirrorAxis < (1/2:ℝ) from co.outer hy).le)
        (isClosed_le (continuous_infDist_pt _) continuous_const)
    exact fun _ hy => lt_of_le_of_lt (show Metric.infDist _ mirrorAxis ≤ (1/2:ℝ) from c hy)
      (by norm_num : (1/2:ℝ) < 1)
  have sd : range (torusMap S w) ⊆ D := by
    rw [← hr']
    rw [← ej] at cd
    exact (show range face.toTestFace.map ⊆ closure (core face.R face.z) by
      rw [face.closure_core_eq oj]; exact subset_union_right).trans cd
  obtain ⟨Z,opz,sz,run⟩ := hc face L oj pos
  rw [hr'] at sz
  obtain ⟨Θ,mΘ⟩ := o.2.2.2.2.2.2.1
  obtain ⟨N₀,oN,sN,act⟩ := nearby o.2.2.2.2.1 (o.2.1 1 one_pos).R_pos mΘ vv
    (self_subset_thickening pδ _) trace pr val (sign o.2.2.2.2.2.1 iy pb)
  have narrow := (sol ((O ∩ D) ∩ (Z ∩ N₀)) ((op.inter od).inter (opz.inter oN))
    (subset_inter (subset_inter sub sd) (subset_inter sz sN))).curve
  obtain ⟨h,result,seen⟩ := (narrow.and act).exists
  obtain ⟨a',v,da,dv,ne,ia,iv,⟨γ,pg,ma,mv⟩,A,c,emb,az,sh,dis,tor,seed,mo,s⟩ := result
  have near := s.choose_spec.choose_spec.2.1.middle
  have near' : closure (core A c) \ core S w ⊆ O := near.trans
    (inter_subset_right.trans (inter_subset_left.trans inter_subset_left))
  have radius : closure (core A c) ⊆ D := by
    intro y hy
    by_cases m : y ∈ core S w
    · exact cd (subset_closure m)
    · exact (near ⟨hy,m⟩).2.1.2
  have ret := show ∃ γ : ℝ, 0 < γ ∧ v ∈ retained γ 3 from ⟨γ,pg,mv⟩
  specialize tor L pos
  have orient := s.oriented_graph az pos co.connected.nonempty
  have bulk := ((orient.barriers s tor pos ret).shells s tor pos co.connected.nonempty).graphs tor pos |>.covered.reference pos |>.moved.mapped.trial pos |>.hodge.minimum.paths.bulk (s.plasma_paths fi)
  have bj := (s.balanced pos pm qh hx' hy' hr' trace val).1
  obtain ⟨u,hu⟩ := co.connected.nonempty
  have axis : circle 0 ∈ core S w :=
    mem_pathComponentIn_self (show JoinedIn (range (torusMap S w))ᶜ (circle 0) u from hu).source_mem
  have energy := bulk.energy s pos bj scale hx' hy' side hr' sh axis
  have rate := energy.rates ph qh pm hr' sh axis
  have flux := rate.flux s fi hx' side hr' sh axis
  have dir := (flux.sample pos).direction pos
  have stack := dir.coercive s fi hx' hy' ps near' ctrl pos side hr' sh axis
  obtain ⟨δ',W,_,_,_,⟨t₁,k,pk,power,back,agree⟩,equil,_,_,_,_,j,jx,jy,jw,_,ran,jump,ej',oj',pj,_,vj,zero',op',sub',shells⟩ :=
    stack.observation_jump tor.R_pos (fun _ hy => radius hy)
  obtain ⟨Ω,qΩ,hΩ,gΩ,_,vΩ,_⟩ := s
  have small : closure (core A c) \ core S w ⊆ Z ∩ N₀ :=
    near.trans (inter_subset_right.trans inter_subset_right)
  have v₁ : closure (core A c) = core A c ∪ range (torusMap A c) := by
    simpa only [ej',ran] using j.closure_core_eq oj'
  have v₂ : range (torusMap S w) ⊆ core A c := by
    refine Subset.trans ?_ sh
    rw [← ej,← hr',face.closure_core_eq oj]
    exact subset_union_right
  have v₃ : range (torusMap A c) ⊆ N₀ := by
    intro y m
    exact (small ⟨v₁.symm ▸ Or.inr m,fun q => dis.le_bot ⟨m,subset_closure q⟩⟩).2
  have t₀ : 0 < t₁ := pos_of_mul_pos_right (power.trans_gt (mul_pos pm (by simpa using qh)))
    (sq_nonneg _)
  have gap₁ (q) (l : ℝ) : back.X q ≠ l • V (torusMap A c q) := by
    rw [← agree,← jy,← jx]
    exact Matched.Resolved.Onset.Sensor.Collar.gap j (K:=torusMap A c) (q:=q)
      (ran.symm.subset (mem_range_self q)) l
  have act₁ := seen da dv emb tor.R_pos v₃ (encloses v₂ gΩ.oo gΩ.co v₁) seed.some back pk t₀ gap₁
  have sees : Sees j :=
    Active.relabel ran.symm.subset (by rw [jx]; exact fun _ => rfl)
      (by rw [jy]; exact agree) act₁
  have ci : C face j L := run j (by rw [ej',ej]; exact small.trans inter_subset_left)

  have d : Stress.StackDomains face.R face.z j.R j.z domain
      (thickening δ (range (torusMap S w)) ∩ ((O ∩ D) ∩ (Z ∩ N₀)))
      (thickening δ' (range (torusMap A c))) := by
    refine ⟨face.emb,j.emb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ej]; exact gΩ.oi
    · rw [ej']; exact gΩ.oo
    · rw [ej]; exact gΩ.ci
    · rw [ej']; exact gΩ.co
    · rw [ej,ej']; exact gΩ.nested
    · rw [ej]; exact gΩ.first
    · rw [ej,ej']; exact gΩ.middle
    · change range face.toTestFace.map ⊆ _
      rw [hr']; exact gΩ.inside
    · change range j.toTestFace.map ⊆ _
      rw [ran] at sub' ⊢
      exact subset_inter (gΩ.outside.trans inter_subset_left) sub'
  obtain ⟨B,f',ν,γ',_,_,pg',_,mν,_,cl,_,strict,dis',sub₁,inc₁,fields⟩ :=
    interior.pair hh ap i (cores 1 one_pos)
  obtain ⟨γ₁,pγ₁,mι⟩ := freq
  refine ⟨L,pos,large,face,j,domain,(thickening δ (range (torusMap S w)) ∩ ((O ∩ D) ∩ (Z ∩ N₀))),_,?_,shells,sees,ci,?_,?_,?_,?_⟩
  · refine ⟨positive,pj,oj,oj',?_,?_,d,?_,?_,jx.trans hy'.symm,vj,zero',
      face.baseJump_of_trace hx' hy' hr' trace val scale,jump,torusMap A c,a',β,?_,ia,ran⟩
    · rw [ej,ej']; exact sh
    · rw [ej']; exact fun _ g => radius g
    · rw [hx']; exact vac
    · rw [hy']; exact vv.mono vΩ.isOpen inter_subset_left
    · rw [jx]; exact seed
  · intro φ
    rw [hy',e]
    unfold meridional
    simp_rw [Pi.smul_apply,meq]
    rw [matched.period]
    exact cur
  · refine ⟨p,hx',hh,hp,interior,a,ap,?_⟩
    rw [ej]
    exact (cores 1 one_pos).inner.inner.trans (cores 1 one_pos).strict.subset
  · exact ⟨torusMap A c,ran,fun φ => by rw [jx,mo]; exact cur⟩
  · refine ⟨B,f',R,z,ν,ι,retained_irrational (by positivity) mν,retained_irrational pγ₁ mι,
      cl,strict,dis',?_,?_,?_⟩
    · rw [ej]; exact sub₁
    · rw [ej]; exact inc₁
    · rw [ej,hx']; exact fun _ => fields L pos _ fun x hx => Set.piecewise_eq_of_mem _ _ _ hx

end Signal

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
