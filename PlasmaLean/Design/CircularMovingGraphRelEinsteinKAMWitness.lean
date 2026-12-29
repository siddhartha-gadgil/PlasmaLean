/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMDevice

/-! # Retaining the actual return witness at nominal pressure -/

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


open Persist.GraphMetric (pulsePermeability pulsePermeability_pos)

/-- Specialize the same centered-return branch used by
`cancelling_return_construction`. Keep the analytic witness immediately
before `ReturnData.solve` erases it. The nominal pressures, the inner
current and the cancelling shell all use the same scale. -/
theorem certified_return (τ M : ℝ) (pt : 0 < τ) :
    let μ := pulsePermeability
    let P : ℝ := 512696.52288
    let Q : ℝ := 461426.870592
    let H : ℝ := 0
    ∃ L : ℝ, 0 < L ∧ M < L ∧
      ∃ (p : Poly) (S w : ℝ → ℝ → ℝ) (η δ : ℝ) (V : Space → Space) (u t x y β : ℝ),
        Seed.Fits p ∧ (∃ κ, IrrationalTorus p S w κ) ∧ 0 < η ∧ 0 < δ ∧
        0 < u ∧ u^3 < t ∧ L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
        x ∈ retained η 3 ∧ y ∈ retained η 3 ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        Sheet p S w V δ L μ P Q ∧
        ∀ O : Set Space, IsOpen O → range (torusMap S w) ⊆ O →
          let U := thickening δ (range (torusMap S w)) ∩ O
          ReturnData S w U V η (t-u^3) x y β ∧
          Persist.GraphMetric.KAMCost.Certified L ∧
          CancellingReturn S w U (L • target p) V L μ P Q H x y β := by
  intro μ P Q H
  have pm : 0 < μ := pulsePermeability_pos
  have pq : Q < P := by norm_num [Q,P]
  have qh : H < Q := by norm_num [H,Q]
  let ε : ℝ := 1/2
  have he : 0 < ε := by norm_num [ε]
  have small : ε < 1 := by norm_num [ε]
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    centered_return_radius ε he small
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad ins
  obtain ⟨imm⟩ := o.immersed as'
  obtain ⟨R₀,B₀,pR,pB,control⟩ := real_central imm pr'
  obtain ⟨γ',j,pos,le,lg,pj,choose⟩ := metric_budget in2.1 pR pB pd' κ
  obtain ⟨b₁,N₁,ε₁,pb₁,pN₁,pε₁,launch⟩ :=
    physical_control d o inside vac as' pδ af pf rad eq ins pc pos lg ps₀ pB
  obtain ⟨C,ε₀,_,pe,get⟩ := choose b₁ N₁ pb₁ pN₁
  obtain ⟨M',large⟩ := eventually_atTop.1 (moving_large (C := C) pm pq qh pj pe)
  obtain ⟨M₁,enough⟩ := pressure_small pε₁ N E (μ*(P-Q)) (μ*(P-H))
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr⟩ := out μ P Q H τ (max (max M M') M₁) pm pq qh pt
  obtain ⟨ml,ml₁⟩ := max_lt_iff.mp ml
  obtain ⟨ml,ml'⟩ := max_lt_iff.mp ml
  obtain ⟨a₁,a₂,V,W,inv,_,_,val,bw,sv,sw,norm,vv,bv,_,_,dist,zero,_⟩ := tr
  refine ⟨L,pl,ml,p,S,w,η,δ,V,u,t,x,y,β,hp,⟨κ,o⟩,in2.1,pδ,pu,lt,e,h,mx,my,cur,sv,?_⟩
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
  obtain ⟨δ',N',m,M'',T,bd,pδ',cap,rr,pm',pM',fit,pair'⟩ := win
  have ma' : x ∈ threeWindow γ' δ' x := ⟨ma,by simp [pδ'.le]⟩
  have central := fit x ma'
  rw [ax,align] at central
  intro O op inc
  have geo : QuadraticGeometry S w (thickening δ (range (torusMap S w)) ∩ O) V η (t-u^3) x y β d' Z :=
    ⟨γ',δ',_,C,j,N',m,M'',_,T,gap,pos,bd,pδ',rr,central,pD,sm,by linarith only [widthD,cap],pm',pM',pair',
      side,by
        filter_upwards [pin.2 1 one_pos,pin.thin br o (cores 1 one_pos).outer op inc] with l hl near
        intro fl sy
        obtain ⟨la,shell⟩ := hl fl.1
        obtain ⟨_,sc,apart⟩ := shell sy
        obtain ⟨thin,os⟩ := near fl.1 sy
        exact la.restrict_outer sc apart (T l) (fit l fl) inc thin os⟩
  have val' : ∀ q, V (torusMap S w q) = a'.X q := by rw [same]; exact val
  have ret := geo.prepare in2.1 mx my as' o.2.2.2.2.1 a' a₂ val' az right left
  have data := ret.prepare in2.1 mx my as' o.2.2.2.2.1 a' a₂ val' az right left
  refine ⟨data,⟨S,w,_,V,η,t-u^3,x,y,β,in2.1,mx,my,data,scale⟩,?_⟩
  apply data.solve in2.1 mx my sv.1 (sv.2.1.mono (isOpen_thickening.inter op) inter_subset_left) (Stress.field_tangent o L) _ pm (fun q => (norm q).1) scale
  intro q
  obtain ⟨v',w'',_,tan,_⟩ := a₁.flow q
  exact ⟨L • (v',w''),by rw [map_smul,tan,Pi.smul_apply,val]⟩

end PlasmaLean.Circular.Construction.Flow
