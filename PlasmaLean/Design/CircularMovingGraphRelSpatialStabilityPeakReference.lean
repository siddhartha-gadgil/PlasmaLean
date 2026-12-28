/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakReturns
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionReferenceCover

/-! # A common reference half-jump bound before the amplitude is chosen -/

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
open Flights

open scoped Classical


def ReferenceJump (U₀ : ℝ) (i o : CurvedFace) (L : ℝ) :=
  (∀ y ∈ range i.toTestFace.map, ‖L • i.X y - L • i.Y y‖ ≤ U₀) ∧
    ∀ y ∈ range o.toTestFace.map, ‖L • o.X y - L • o.Y y‖ ≤ U₀

private theorem core_jump {L u A N : ℝ} {X Y : Space}
    (pl : 0 < L) (pu : 0 < u) (pn : 0 < N) (scale : L^2*u^3 = A) (large : √A < L)
    (size : ‖Y-X‖ ≤ u^2*N) : ‖L • X - L • Y‖ ≤ √A*N := by
  have a : 0 < A := scale ▸ (by positivity : 0 < L^2*u^3)
  have lb : A < L^2 := by nlinarith [Real.sq_sqrt a.le,Real.sqrt_nonneg A]
  have uu : u ≤ 1 := by
    by_contra! e
    have bound := one_lt_pow₀ e (by norm_num : (3:ℕ) ≠ 0)
    exact lb.not_ge ((le_mul_of_one_le_right (sq_nonneg L) bound.le).trans_eq scale)
  have q : L*u^2 ≤ √A := by
    apply Real.le_sqrt_of_sq_le
    rw [← scale,show (L*u^2)^2 = L^2*u^3*u by ring]
    exact mul_le_of_le_one_right (by positivity) uu
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pl,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left size pl.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q pn.le

/-- Choose the reference surface, the two covers and the clearance
before imposing an arbitrarily large lower bound on amplitude. Other
narrowing requirements, such as the wall gap, remain available. -/
theorem measured_reference {C : CurvedFace → CurvedFace → ℝ → Prop} (hc : ByNarrowing C)
    (μ P Q τ σ : ℝ) (pm : 0 < μ) (pq : Q < P) (qh : 0 < Q)
    (pt : 0 < τ) (pσ : 0 < σ) :
    ∃ (K : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ ∀ M : ℝ, ∃ L : ℝ, 0 < L ∧ M < L ∧
      ∃ i o U V D, ReferenceStack i o L μ P Q U V D ∧ CoerciveShells i P Q μ L o D σ ∧
        C i o L ∧ ReferenceInterior i o L μ τ ∧ ReferenceJump U₀ i o L ∧ ReferenceCover K ρ i o := by
  obtain ⟨price,p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,fit,vac,ap,pη,pδ,pN,i,o,_,cores,small,_,_,
    ⟨γ₀,pγ₀,mι⟩,ak,K₀,cover,get⟩ := measured_returns (1/2) (by norm_num) (by norm_num)
  obtain ⟨A₀,h₀,ω,γ',_,_,pg',_,mω,_,cl,_,strict,dis₀,sub₀,inc,fields⟩ :=
    small.pair hh ap i (cores 1 one_pos)
  have co := (cores 1 one_pos).outer
  obtain ⟨u₀,hu⟩ := co.connected.nonempty
  have axis : circle 0 ∈ core S w :=
    mem_pathComponentIn_self (show JoinedIn (range (torusMap S w))ᶜ (circle 0) u₀ from hu).source_mem
  obtain ⟨ρ,W₀,pρ,ow,iw,floor⟩ := safety_open o ak axis
  obtain ⟨M',large'⟩ := pressure_small pρ N 0 (μ*(P-Q)) (μ*(P-0))
  refine ⟨K₀,ρ,max (√(μ*(P-Q))*N) (price μ τ (Q-0)),pρ,?_⟩
  intro M
  obtain ⟨L,pos,large,u,t,pu,lt,scale,tot,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,sv,vv,bv,zero,per,⟨r,pr,trace,val⟩,gap,sol⟩ := get μ P Q 0 τ (max (max M M') (√(μ*(P-Q)))) pm pq qh pt
  obtain ⟨large,ll⟩ := max_lt_iff.mp large
  obtain ⟨large,lim⟩ := max_lt_iff.mp large
  have tiny := (large' L u t lim pu (lt_trans (by positivity) lt) scale tot).1
  have ix := retained_irrational pη mx
  have dom : range (torusMap S w) ⊆ domain := fun _ hv => o.in_domain hv
  have fi := inner_frame o ak dom trace val gap
  have ax : AnalyticOnNhd ℝ (target p ∘ torusMap S w) univ :=
    fun q hq => (target_analytic p (dom (mem_range_self q))).comp (ak q hq)
  obtain ⟨f,hx,hy,hw,hl,hr,rad,⟨matched,meq⟩⟩ := matched_face o.2.2.2.2.1 ak ax trace pr ix val fi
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
  obtain ⟨O,op,sub,ctrl⟩ := face.inner_estimate oj (lt_min (half_pos pσ) (by norm_num : (0:ℝ)<1/4))
  rw [hr'] at sub
  obtain ⟨Z,opz,sz,run⟩ := hc face L oj pos
  rw [hr'] at sz
  have ph := qh.trans pq
  let D := {y : Space | Metric.infDist y mirrorAxis < 1}
  have od : IsOpen D := isOpen_lt (continuous_infDist_pt _) continuous_const
  have cd : closure (core S w) ⊆ D := by
    have c : closure (core S w) ⊆ {y | Metric.infDist y mirrorAxis ≤ 1/2} :=
      closure_minimal (fun _ hy => (show Metric.infDist _ mirrorAxis < 1/2 from co.outer hy).le)
        (isClosed_le (continuous_infDist_pt _) continuous_const)
    exact fun _ hy => lt_of_le_of_lt (c hy) (by norm_num : (1:ℝ)/2 < 1)
  have sd : range (torusMap S w) ⊆ D := by
    rw [← hr']
    rw [← ej] at cd
    exact (show range face.toTestFace.map ⊆ closure (core face.R face.z) by
      rw [face.closure_core_eq oj]; exact subset_union_right).trans cd
  obtain ⟨h,a',v,da,dv,ne,ia,iv,⟨γ,pg,ma,mv⟩,A,c,emb,cover',az,sh,dis,tor,seed,mo,cost,s⟩ :=
    (sol ((O ∩ D) ∩ (Z ∩ W₀)) ((op.inter od).inter (opz.inter ow))
      (subset_inter (subset_inter sub sd) (subset_inter sz iw))).exists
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
  have energy := bulk.energy s pos bj scale hx' hy' side hr' sh axis
  have rate := energy.rates ph qh pm hr' sh axis
  have flux := rate.flux s fi hx' side hr' sh axis
  have dir := (flux.sample pos).direction pos
  have stack := dir.coercive s fi hx' hy' pσ near' ctrl pos side hr' sh axis
  obtain ⟨δ',W,_,_,_,alt,equil,_,_,_,_,j,jx,jy,jw,_,ran,jump,ej',oj',pj,_,vj,zero',op',sub',shells⟩ :=
    stack.observation_jump tor.R_pos (fun _ hy => radius hy)
  have narrow : closure (core j.R j.z) \ core face.R face.z ⊆ Z := by
    rw [ej',ej]
    exact fun _ hy => (near hy).2.2.1
  have jo : range j.toTestFace.map ⊆ closure (core A c) \ core S w := by
    intro y hy
    refine ⟨?_,fun h => disjoint_left.mp dis (ran ▸ hy) (subset_closure h)⟩
    rw [← ej',j.closure_core_eq oj']
    exact Or.inr hy
  obtain ⟨_,_,_,dom',_,vac',_⟩ := s
  let mid := thickening δ (range (torusMap S w)) ∩ ((O ∩ D) ∩ (Z ∩ W₀))
  let ext := thickening δ' (range (torusMap A c))
  have d : Stress.StackDomains face.R face.z j.R j.z domain mid ext := by
    refine ⟨face.emb,j.emb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ej]; exact dom'.oi
    · rw [ej']; exact dom'.oo
    · rw [ej]; exact dom'.ci
    · rw [ej']; exact dom'.co
    · rw [ej,ej']; exact dom'.nested
    · rw [ej]; exact dom'.first
    · rw [ej,ej']; exact dom'.middle
    · change range face.toTestFace.map ⊆ _
      rw [hr']; exact dom'.inside
    · change range j.toTestFace.map ⊆ _
      rw [ran] at sub' ⊢
      exact subset_inter (dom'.outside.trans inter_subset_left) sub'
  refine ⟨L,pos,large,face,j,domain,mid,ext,?_,shells,run j narrow,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · refine ⟨positive,pj,oj,oj',?_,?_,d,?_,?_,jx.trans hy'.symm,vj,zero',
      face.baseJump_of_trace hx' hy' hr' trace val scale,jump,torusMap A c,a',β,?_,ia,ran⟩
    · rw [ej,ej']; exact sh
    · rw [ej']; exact fun _ hy => radius hy
    · rw [hx']; exact vac
    · rw [hy']; exact vv.mono vac'.isOpen inter_subset_left
    · rw [jx]; exact seed
  · intro φ
    rw [hy',e]
    unfold meridional
    simp_rw [Pi.smul_apply,meq]
    rw [matched.period L φ]
    exact cur
  · refine ⟨p,hx',hh,fit,small,a,ap,?_⟩
    rw [ej]
    exact (cores 1 one_pos).inner.inner.trans (cores 1 one_pos).strict.subset
  · exact ⟨torusMap A c,ran,fun φ => by rw [jx,mo]; exact cur⟩
  · refine ⟨A₀,h₀,R,z,ω,ι,retained_irrational (by positivity) mω,retained_irrational pγ₀ mι,
      cl,strict,dis₀,?_,?_,?_⟩
    · rw [ej]; exact sub₀
    · rw [ej]; exact inc
    · rw [ej,hx']
      intro E
      exact fields L pos _ fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  · constructor
    · intro y hy
      rw [hx',hy']
      exact (core_jump pos pu pN scale ll (bv y (self_subset_thickening pδ _ (hr' ▸ hy))).1).trans
        (le_max_left ..)
    intro y hy
    rw [jx,jy]
    obtain ⟨q,rfl⟩ := ran ▸ hy
    obtain ⟨_,_,pc,eq,tr,val'⟩ := alt
    rw [val',norm_sub_rev]
    exact (cost pc eq tr q).trans (le_max_right ..)
  refine ⟨hr'.symm ▸ cover,ran.symm ▸ cover',?_,?_,?_⟩
  · intro y hy
    exact (floor _ (iw (hr' ▸ hy))).2.2
  · intro y hy
    exact (floor _ (near (jo hy)).2.2.2).1
  intro y hy
  rw [jx]
  have f := (floor _ (near (jo hy)).2.2.2).2.1
  have d := (bv y (near (jo hy)).1).1
  linarith [abs_le.mp (abs_norm_sub_norm_le (V y) (target p y)) |>.1]

end Persist.GraphMetric.Conduction
end PlasmaLean.Circular.Construction.Flow
