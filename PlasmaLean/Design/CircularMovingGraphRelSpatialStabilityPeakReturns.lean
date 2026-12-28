/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakStack

/-! # Fixed angular covers and outer current prices before choosing the amplitude -/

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


open Persist.GraphMetric.Conduction
open scoped NNReal
open Flights

/-- The first face and its square are chosen before any lower bound
on the amplitude. The square for the second face uses at most twice
the Lipschitz constant of the first one, at every amplitude. -/
theorem Persist.GraphMetric.Conduction.measured_returns (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (Z : ℝ → ℝ → ℝ → ℝ) (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧
      0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ (∃ θ, WidthPair p θ a) ∧ AnalyticOnNhd ℝ (torusMap R z) univ ∧
      (∃ γ : ℝ, 0 < γ ∧ ι ∈ retained γ 1) ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K₀ : ℝ≥0, PolarCover K₀ (range (torusMap S w)) ∧
      ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
      ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
        L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
        ∃ x ∈ retained η 3, ∃ y ∈ retained η 3, u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
        |x-κ| < 2*u^2 ∧ |y-κ| < 1/4 ∧ ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        let T := torusMap S w
        let U := thickening δ (range T)
        ∃ V : Space → Space, Sheet p S w V δ L μ P Q ∧ VacuumField U V ∧
          (∀ q ∈ U, ‖V q - target p q‖ ≤ u^2*N ∧
            ‖fderiv ℝ V q - fderiv ℝ (target p) q‖ ≤ u^2*N) ∧
          ZeroPeriod T (L • target p) ∧ (∀ φ, meridional T (L • V) φ = L*(2*π*β)) ∧
          (∃ r : ℝ, 0 < r ∧ ∃ tr : WindingTrace T (target p ∘ T) (u^3) x r β,
            ∀ q, V (T q) = tr.X q) ∧
          (∃ c : ℝ, 0 < c ∧ ∀ q, ∀ l : ℝ, c ≤ ‖V (T q) - l • target p (T q)‖) ∧
          ∀ O : Set Space, IsOpen O → range T ⊆ O →
          MeasuredReturn (2*K₀) S w (U ∩ O) (L • target p) V L μ P Q H x y β (Z μ τ (Q-H)) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    centered_return_radius ε he small
  obtain ⟨K₀,cover⟩ := torus_polar o.2.2.2.2.1
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := Persist.exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad ins
  obtain ⟨imm⟩ := o.immersed as'
  obtain ⟨R₀,B₀,pR,pB,control⟩ := real_central imm pr'
  obtain ⟨γ',j,ρ₀,B',m,M'',pos,le,lg,pj,pρ,pB',pm₀,pM₀,choose⟩ := measured_metric_budget in2.1 pR pB pd' κ
  obtain ⟨b₁,N₁,ε₁,pb₁,pN₁,pε₁,launch⟩ :=
    physical_control d o inside vac as' pδ af pf rad eq ins pc pos lg ps₀ pB
  obtain ⟨C,ε₀,_,pe,get⟩ := choose b₁ N₁ pb₁ pN₁
  refine ⟨MetricSheet.currentPrice ρ₀ B' m M'',p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,hp,vac,ap,in2.1,pδ,pN,i,o,pair,cores,interior,⟨θ,width⟩,ar,
    ⟨2*γ,by linarith only [in1.1],in1.2.2⟩,as',K₀,cover,?_⟩
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨M',large⟩ := eventually_atTop.1 (moving_large (C := C) pm pq qh pj pe)
  obtain ⟨M₁,enough⟩ := pressure_small pε₁ N E (μ*(P-Q)) (μ*(P-H))
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr⟩ := out μ P Q H τ (max (max M M') M₁) pm pq qh pt
  obtain ⟨ml,ml₁⟩ := max_lt_iff.mp ml
  obtain ⟨ml,ml'⟩ := max_lt_iff.mp ml
  obtain ⟨a₁,a₂,V,W,inv,_,_,val,bw,sv,sw,norm,vv,bv,_,_,dist,zero,_⟩ := tr
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,V,sv,vv,bv,zero,?_,
    ⟨r',pr',a₁,val⟩,⟨g*u^2,by positivity,fun q l => (dist q l).1⟩,?_⟩
  · intro φ
    unfold meridional
    simp_rw [Pi.smul_apply,val]
    exact a₁.period L φ
  have scale : L^2*(t-u^3) = μ*(Q-H) := by linarith only [e,h]
  obtain ⟨pD,tiny,smallD,_,widthD,sm,gap⟩ := large L ml'.le u t x y pu e h xy yx
  have cov := self_subset_thickening pδ (range (torusMap S w))
  have short := (enough L u t ml₁ pu (lt_trans (by positivity) lt) e h).1
  have ma : x ∈ retained γ' 3 := fun n hn k =>
    (div_le_div_of_nonneg_right le (by positivity)).trans (mx n hn k)
  obtain ⟨J,br,b₂,D₂,δ₂,Y,pin,α,J₀,pα,seeds,ac⟩ :=
    launch sg ex (cores 1 one_pos).outer v.1 short.le ix pr' ma a₁ inv val vv bv
  obtain ⟨a',Z,same,az,right,left,align⟩ := br.aligned inside o as' a₁ pr' vv cov val
    (retained_irrational in2.1 fx)
  obtain ⟨ax,mark,mov,phys⟩ := pin.physical
  have side : -(sgn*σ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (by intro e'; simp [e'] at st) (by intro e'; simp [e'] at sg))
  have hu : u^3 ≤ 1 := pow_le_one₀ pu.le (by nlinarith only [lo,ix])
  have base : (induced (stripSurface d V Y x) (V ∘ stripSurface d V Y x)).RealBounds
      (J₀ x) R₀ B₀ := by
    obtain ⟨a₀,ej⟩ := seeds x ⟨ma,by simp [pα.le]⟩
    rw [ej]
    have eqA := ax.trans align
    have val' : ∀ q, V (torusMap S w q) = a'.X q := by rw [same]; exact val
    have ev : V ∘ (torusMap S w ∘ relabel Z) = a'.X ∘ relabel Z := funext fun q => val' _
    clear ej
    revert a₀
    rw [eqA,ev]
    exact control a' az right hu le_rfl
  obtain ⟨w₁,pw₁,wa,ctrl⟩ := ac (fun q _ => (base.determinant q).2)
  have smallT : t-u^3 ≤ 1 := by
    nlinarith only [smallD,pD,Real.sq_sqrt (sub_pos.mpr lt).le]
  have win := get pw₁ pu ma ix iy ⟨sub_pos.mpr lt,smallT⟩ tiny
    (fun i hi => seeds i ⟨hi.1,hi.2.trans wa⟩) ctrl base
  obtain ⟨δ',N',T,bd,pδ',cap,rr,pm',pM',fit,pair'⟩ := win
  have ma' : x ∈ threeWindow γ' δ' x := ⟨ma,by simp [pδ'.le]⟩
  have central := (fit x ma').1
  rw [ax,align] at central
  intro O op inc
  have val' : ∀ q, V (torusMap S w q) = a'.X q := by rw [same]; exact val
  have base : range (stripSurface d V Y x) = range (torusMap S w) := by
    rw [ax,align,range_comp,show range (relabel Z) = univ by
      apply Set.eq_univ_of_forall
      intro q
      exact ⟨(a'.A q,q.2),Prod.ext (left q) rfl⟩,image_univ]
  have basecov : PolarCover K₀ (range (stripSurface d V Y x)) := by rwa [base]
  have bd₀ : range (stripSurface d V Y x) ⊆ domain := by
    rw [base]
    exact fun _ h => o.in_domain h
  have ctr := ((pin.2 1 one_pos).self_of_nhds ma).1.1.2.2.2.2.1
  obtain ⟨ξ,pξ,up⟩ := PolarCover.near ctr basecov bd₀
  refine measured_stack T in2.1 mx my gap pos bd pδ' pD sm (by linarith only [widthD,cap])
    pm' pM' pair' as' o.2.2.2.2.1 a' (by rw [sub_add_cancel]; exact a₂) val' az right left
    rr central sv.1 (sv.2.1.mono (isOpen_thickening.inter op) inter_subset_left)
    (Stress.field_tangent o L) ?_ pm (fun q => (norm q).1) scale pl
      ⟨(sub_pos.mpr lt).le,smallT⟩ pρ pB' cur.2.le (fun z h => (fit z h).2) side ?_
  · intro q
    obtain ⟨v',w'',_,tan,_⟩ := a₁.flow q
    exact ⟨L • (v',w''),by rw [map_smul,tan,Pi.smul_apply,val]⟩
  filter_upwards [pin.2 ξ pξ,pin.thin br o (cores 1 one_pos).outer op inc] with l hl near
  intro fl sy
  obtain ⟨la,shell⟩ := hl fl.1
  obtain ⟨close,sc,apart⟩ := shell sy
  obtain ⟨thin,os⟩ := near fl.1 sy
  have tor := la.1.2.1
  rw [show (d.k:ℝ)-offset d l/(2*π) = l by
    rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']; ring] at tor
  have emb := la.1.2.2.2.2.1
  refine ⟨_,_,emb,up emb close,la.2,sc.1,apart,tor,(fit l fl).1,?_⟩
  intro U sub'
  have a := sc.2 U sub'
  exact ⟨a.inner,a.outer,a.oi,a.oo,a.ci,a.co,a.nested,a.first,
    fun _ hz => ⟨a.middle hz,thin hz⟩,
    fun _ hz => ⟨(a.inside hz).1,(a.inside hz).2,inc hz⟩,
    fun _ hz => ⟨⟨(a.outside hz).1,os hz⟩,(a.outside hz).2⟩⟩

end PlasmaLean.Circular.Construction.Flow
