/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelMotion

/-! # Reference fields with the central small denominator bound and outer winding -/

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

namespace ReferenceAudit

section
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c τ β x : ℝ}
  {f : ℝ → ℝ} {r : ℝ} {H : ℝ ≃o ℝ} {d : SectionWitness F R z ι}

open RotationSeries

theorem restrict_labelled {Z : ℝ → Plane} (go : MovingLaunch d V B x β Z)
    (control : ShellControl d V B Z (offset d x))
    (apart : Disjoint (range (sweptMap B Z (offset d x) d.k)) (closure (core R z)))
    {t m M : ℝ} (S : MetricSheet t m M β)
    (eq : S.g = induced (sweptMap B Z (offset d x) d.k) (B ∘ sweptMap B Z (offset d x) d.k))
    {O : Set Space} (inc : range (torusMap R z) ⊆ O)
    (near : closure (core (sweepR B Z (offset d x) d.k) (sweepZ B Z (offset d x) d.k)) \
      core R z ⊆ O)
    (out : range (sweptMap B Z (offset d x) d.k) ⊆ O) :
    Normalized (sweepR B Z (offset d x) d.k) (sweepZ B Z (offset d x) d.k) →
    LabelledOuter S R z (V ∩ O) B x := by
  intro lab
  have tor := go.1.2.1
  rw [show (d.k:ℝ)-offset d x/(2*π) = x by
    rw [offset,mul_div_cancel_left₀ _ two_pi_pos.ne']; ring] at tor
  refine ⟨sweepR B Z (offset d x) d.k,sweepZ B Z (offset d x) d.k,
    lab,go.1.2.2.2.2.1,go.2,control.1,apart,tor,eq,?_⟩
  intro U sub
  have a := control.2 U sub
  exact ⟨a.inner,a.outer,a.oi,a.oo,a.ci,a.co,a.nested,a.first,
    fun _ hz => ⟨a.middle hz,near hz⟩,
    fun _ hz => ⟨(a.inside hz).1,(a.inside hz).2,inc hz⟩,
    fun _ hz => ⟨⟨(a.outside hz).1,out hz⟩,(a.outside hz).2⟩⟩

end

/-- The section and the domain of its launch are fixed along with the
first reference torus. This retains the data needed for the moving family. -/
def SectionData (p : Poly) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  ∃ (F : Flow p (2*π)) (d : SectionWitness F R z ι) (a l : ℝ),
    (∀ x, d.Z x ∈ F.LaunchDomain) ∧ ConfiningCore ((1:ℝ) • target p) R z a l

theorem labelled_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧
      0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      SmallInterior p ∧ (∃ θ, WidthPair p θ a) ∧ AnalyticOnNhd ℝ (torusMap R z) univ ∧
      (∃ γ : ℝ, 0 < γ ∧ ι ∈ retained γ 1) ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      κ ∈ retained (2*η) 1 ∧ SectionData p S w κ ∧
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
          LabelledReturn S w (U ∩ O) (L • target p) V L μ P Q H x y β := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,interior,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',s₀,pk,pδ,pN,pε,pE,pg,pd',pr',ps₀,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    centered_return_radius ε he small
  refine ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,hh,hp,vac,ap,in2.1,pδ,pN,i,o,pair,cores,interior,⟨θ,width⟩,ar,
    ⟨2*γ,by linarith only [in1.1],in1.2.2⟩,as',in2.2.2,
    ⟨F,d,b,ε,fun x => sub (self_subset_cthickening _ (mem_range_self x)),(cores 1 one_pos).outer⟩,?_⟩
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad ins
  obtain ⟨imm⟩ := o.immersed as'
  obtain ⟨R₀,B₀,pR,pB,control⟩ := real_central imm pr'
  obtain ⟨γ',j,pos,le,lg,pj,choose⟩ := metric_budget in2.1 pR pB pd' κ
  obtain ⟨b₁,N₁,ε₁,pb₁,pN₁,pε₁,launch⟩ :=
    physical_control d o inside vac as' pδ af pf rad eq ins pc pos lg ps₀ pB
  obtain ⟨C,ε₀,_,pe,get⟩ := choose b₁ N₁ pb₁ pN₁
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
  obtain ⟨δ',N',m,M'',T,bd,pδ',cap,rr,pm',pM',fit,pair'⟩ := win
  have ma' : x ∈ threeWindow γ' δ' x := ⟨ma,by simp [pδ'.le]⟩
  have central := fit x ma'
  rw [ax,align] at central
  intro O op inc
  have geo : LabelledGeometry S w (thickening δ (range (torusMap S w)) ∩ O) V η (t-u^3) x y β d' Z :=
    ⟨γ',δ',_,C,j,N',m,M'',_,T,gap,pos,bd,pδ',rr,central,pD,sm,by linarith only [widthD,cap],pm',pM',pair',
      side,by
        filter_upwards [pin.2 (a/2) (half_pos ap),pin.thin br o (cores 1 one_pos).outer op inc] with l hl near
        intro fl sy
        obtain ⟨la,shell⟩ := hl fl.1
        obtain ⟨nearby,sc,apart⟩ := shell sy
        obtain ⟨thin,os⟩ := near fl.1 sy
        apply restrict_labelled la sc apart (T l) (fit l fl) inc thin os
        have eqA := ax.trans align
        change C1Move (stripSurface d V Y x) (stripSurface d V Y l) (a/2) at nearby
        rw [eqA] at nearby
        obtain ⟨px,pu'⟩ := jump_inverse_periods a' left right
        exact normalized_motion o ap ((cores 1 one_pos).inner.inner.trans
          (cores 1 one_pos).strict.subset) (continuousOn_univ.mp az.continuousOn) px pu'
          (la.1.2.1 1 one_pos) nearby⟩
  have val' : ∀ q, V (torusMap S w q) = a'.X q := by rw [same]; exact val
  apply geo.prepare in2.1 mx my as' o.2.2.2.2.1 a' a₂ val' az right left sv.1 (sv.2.1.mono (isOpen_thickening.inter op) inter_subset_left) (Stress.field_tangent o L) _ pm (fun q => (norm q).1) scale
  intro q
  obtain ⟨v',w'',_,tan,_⟩ := a₁.flow q
  exact ⟨L • (v',w''),by rw [map_smul,tan,Pi.smul_apply,val]⟩
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
