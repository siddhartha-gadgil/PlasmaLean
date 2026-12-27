/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingBaseJump
public import PlasmaLean.Design.CircularMovingCoercive

/-! # Pointwise jumps on both oriented faces of a cancelling pressure stack -/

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

/-- Choose the second face in any prescribed neighbourhood of the first,
after the amplitude and the inner reference traces have been fixed. -/
theorem cancelling_coercive_jumps (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧
      0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ (∃ θ, WidthPair p θ a) ∧ AnalyticOnNhd ℝ (torusMap R z) univ ∧
      (∃ γ : ℝ, 0 < γ ∧ ι ∈ retained γ 1) ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      (∃ (A h : ℝ → ℝ → ℝ) (ω γ : ℝ), IrrationalTorus p A h ω ∧
        AnalyticOnNhd ℝ (torusMap A h) univ ∧ 0 < γ ∧ γ ≤ 1 ∧
        ω ∈ retained (2*γ) 1 ∧ PairC1 p A h R z ω ι ∧
        closure (core A h) ⊆ core R z ∧ range (torusMap A h) ⊆ core R z ∧
        core A h ⊂ core R z ∧
        Disjoint (range (torusMap A h)) (range (torusMap R z)) ∧
        range (torusMap A h) ⊆ core S w ∧ range (torusMap R z) ⊆ core S w ∧
        ∀ L : ℝ, 0 < L → ∀ E : Space → Space,
          let B := (core S w).piecewise (L • target p) E
          FieldTorus B A h ω ∧ FieldTorus B R z ι) ∧
      ∀ μ P Q τ M : ℝ, 0 < μ → Q < P → 0 < Q → 0 < τ →
      ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
        L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-0) ∧
        ∃ x ∈ retained η 3, ∃ y ∈ retained η 3, u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
        |x-κ| < 2*u^2 ∧ |y-κ| < 1/4 ∧ ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        let T := torusMap S w
        let U := thickening δ (range T)
        ∃ V : Space → Space, Sheet p S w V δ L μ P Q ∧ VacuumField U V ∧
          (∀ q ∈ U, ‖V q - target p q‖ ≤ u^2*N ∧
            ‖fderiv ℝ V q - fderiv ℝ (target p) q‖ ≤ u^2*N) ∧
          ZeroPeriod T (L • target p) ∧ (∀ φ, meridional T (L • V) φ = L*(2*π*β)) ∧
          ∃ (r : ℝ) (i : CurvedFace), 0 < r ∧ i.X = target p ∧ i.Y = V ∧ i.ω = x ∧ i.lower = r ∧
          i.Outward (core S w) ∧ range i.toTestFace.map = range T ∧
          (∀ a u, 0 < i.R a u) ∧ i.BaseJump L μ P Q ∧
          (∀ φ, meridional i.toTestFace.map (L • i.Y) φ = L*(2*π*β)) ∧
          WallFrame T (target p ∘ T) (V ∘ T) ∧
          ∀ σ : ℝ, 0 < σ → ∀ W : Set Space,
          IsOpen W → range i.toTestFace.map ⊆ W → ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ a' v : ℝ,
          |a'-x| < h ∧ |v-y| < h ∧ a' ≠ x ∧ Irrational a' ∧ Irrational v ∧
          (∃ γ : ℝ, 0 < γ ∧ a' ∈ retained γ 3 ∧ v ∈ retained γ 3) ∧
          ∃ A c : ℝ → ℝ → ℝ, EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
            closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
            FieldTorus (L • V) A c a' ∧
            Nonempty (MarkedSeed (torusMap A c) (V ∘ torusMap A c) a' β) ∧
            (∀ φ, meridional (torusMap A c) (L • V) φ = L*(2*π*β)) ∧
            (∀ y ∈ closure (core A c), Metric.infDist y mirrorAxis < 1) ∧
            ∃ U' : Set Space, U' ⊆ U ∧
            CurvedStack S w A c U' (L • target p) V L μ P Q 0 v 0 ∧
            CoerciveShellStack i S w A c (L • target p) V L μ P Q 0 v 0 σ ∧
            ∃ (j : CurvedFace) (D : Set Space), j.X = V ∧ j.ω = v ∧
              range j.toTestFace.map = range (torusMap A c) ∧ core j.R j.z = core A c ∧
              j.BaseJump L μ Q 0 ∧ j.Outward (core j.R j.z) ∧ (∀ a u, 0 < j.R a u) ∧
              IsOpen D ∧ range j.toTestFace.map ⊆ D ∧ VacuumField D (L • j.Y) ∧
              poloidalPeriod (L • j.Y) j.R j.z 0 = 0 ∧
              Equilibrium (core A c ∪ D) μ
                ((core S w).piecewise (fun _ => P) ((core A c).piecewise (fun _ => Q) (fun _ => 0)))
                ((core S w).piecewise (L • target p)
                  ((core A c).piecewise (L • V) (L • j.Y))) ∧
              CoerciveShells i P Q μ L j D σ ∧
              closure (core j.R j.z) \ core i.R i.z ⊆ W := by
  obtain ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,hp,vac,ap,pη,pδ,pN,i,o,pair,cores,interior,width,ar,freq,ak,get⟩ :=
    cancelling_return_construction ε he small
  refine ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,hp,vac,ap,pη,pδ,pN,i,o,pair,cores,interior,width,ar,freq,ak,?_,?_⟩
  · obtain ⟨A,h,ω,γ,tor,an,pg,lg,ret,pa,cl,surf,strict,dis,sub,inc,fields⟩ :=
      interior.pair hh ap i (cores 1 one_pos)
    refine ⟨A,h,ω,γ,tor,an,pg,lg,ret,pa,cl,surf,strict,dis,sub,inc,?_⟩
    intro l pl E
    exact fields l pl _ fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  intro μ P Q τ M pm pq qh pt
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
  refine ⟨L,pos,large,u,t,pu,lt,scale,tot,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,sv,vv,bv,zero,per,r,face,pr,(congrArg TestFace.X e).trans hx,
    (congrArg TestFace.Y e).trans hy,(congrArg TestFace.ω e).trans hw,
    (congrArg ClockFace.lower eq).trans hl,side,hr',positive,
    face.baseJump_of_trace hx' hy' hr' trace val scale,?_,fi,?_⟩
  · intro φ
    rw [hy',e]
    unfold meridional
    simp_rw [Pi.smul_apply,meq]
    exact matched.period L φ
  intro σ pσ Z opz sz
  rw [hr'] at sz
  have ej : core face.R face.z = core S w := by unfold core; rw [← hr']; rfl
  have oj : face.Outward (core face.R face.z) := by rwa [ej]
  obtain ⟨O,op,sub,ctrl⟩ := face.inner_estimate oj (lt_min (half_pos pσ) (by norm_num : (0:ℝ)<1/4))
  rw [hr'] at sub
  have ph := qh.trans pq
  let D := {y : Space | Metric.infDist y mirrorAxis < 1}
  have od : IsOpen D := isOpen_lt (continuous_infDist_pt _) continuous_const
  have cd : closure (core S w) ⊆ D := by
    have c : closure (core S w) ⊆ {y | Metric.infDist y mirrorAxis ≤ ε} :=
      closure_minimal (fun _ hy => (show Metric.infDist _ mirrorAxis < ε from co.outer hy).le)
        (isClosed_le (continuous_infDist_pt _) continuous_const)
    exact fun _ hy => lt_of_le_of_lt (c hy) small
  have sd : range (torusMap S w) ⊆ D := by
    rw [← hr']
    rw [← ej] at cd
    exact (show range face.toTestFace.map ⊆ closure (core face.R face.z) by
      rw [face.closure_core_eq oj]; exact subset_union_right).trans cd
  filter_upwards [(sol ((O ∩ D) ∩ Z) ((op.inter od).inter opz)
    (subset_inter (subset_inter sub sd) sz)).curve] with h result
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
  have stack := dir.coercive s fi hx' hy' pσ near' ctrl pos side hr' sh axis
  obtain ⟨δ',W,_,_,_,_,equil,_,_,_,_,j,jx,jy,jw,_,ran,jump,ej',oj',pj,_,vj,zero',op',sub',shells⟩ :=
    stack.observation_jump tor.R_pos (fun _ hy => radius hy)
  rw [← jy] at equil
  refine ⟨a',v,da,dv,ne,ia,iv,⟨γ,pg,ma,mv⟩,A,c,emb,az,sh,dis,tor,seed,mo,fun _ hy => radius hy,
    _,inter_subset_left,s,stack,j,_,jx,jw,ran,ej',jump,oj',pj,op',sub',vj,zero',equil,shells,?_⟩
  rw [ej',ej]
  exact near.trans (inter_subset_right.trans inter_subset_right)

end PlasmaLean.Circular.Construction.Flow
