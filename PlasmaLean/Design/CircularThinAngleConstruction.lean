/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpAngleConstruction

/-! # Arbitrarily thin first annuli in angled construction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem thin_angled_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ μ P Q M τ : ℝ, 0 < μ → Q < P → 0 < τ →
      ∃ (L δ t y r β g : ℝ) (W : Space → Space),
        0 < L ∧ M < L ∧ 0 < δ ∧ 0 < t ∧ L^2*t = μ*(P-Q) ∧ Irrational y ∧ 0 < r ∧
        0 < g ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        let K := torusMap S w
        let U := thickening δ (range K)
        Sheet p S w W δ L μ P Q ∧ ZeroPeriod K (L • target p) ∧ (∀ φ, meridional K (L • W) φ = L*(2*π*β)) ∧
        (∀ q (l : ℝ), g ≤ ‖W (K q) - l • target p (K q)‖) ∧
        (∃ tr : WindingTrace K (target p ∘ K) t y r β, ∀ v, W (K v) = tr.X v) ∧
        ∀ O : Set Space, IsOpen O → range K ⊆ O →
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
          closure (core A c) \ core S w ⊆ O ∧
          FieldTorus (L • W) A c x ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
          (∀ φ, meridional (torusMap A c) (L • W) φ = L*(2*π*β)) ∧
          Nonempty (MarkedSeed (torusMap A c) (W ∘ torusMap A c) x β) ∧
          ∀ ξ : ℝ, 0 < ξ → ∃ v Δ : ℝ, Irrational v ∧
            (∃ γ : ℝ, 0 < γ ∧ v ∈ CoilControl.retained γ 3) ∧ v ≠ x ∧ 0 < Δ ∧
            ∀ H : ℝ, H ≤ Q → Q-H < Δ →
            ∃ j : ℝ, |j-β| < ξ ∧ β*(j-β) < 0 ∧ 0 < β*j ∧
              AngledStack S w A c U (L • target p) W L μ P Q H v j := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,ak,
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,rad₀,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    period_return_construction ε he small
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  obtain ⟨sgn,st,ex⟩ := exterior_side d o (cores 1 one_pos).outer inside cf pf eq rad ins
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,?_⟩
  intro μ P Q M τ pm pq pt
  obtain ⟨L,pl,ml,u,t,pu,_,scale,_,v,w',rest⟩ := out μ P Q (Q-1) τ M pm pq (by linarith) pt
  obtain ⟨y,_,_,_,ix,iy',fx,fy,iy,_,_,_,_,_,_,_,r,_,β,pr',pd',pb,cur,tr⟩ := rest
  obtain ⟨b',_,W,_,pd,_,bw,_,sw,_,ji,vv,bv,_,_,sep,_,_,zero,_,mer⟩ :=
    balanced_traces d pm pl o sg st ex (cores 1 one_pos).outer inside ak af pf rad eq v w'
      ix iy' pr' pd' in2.1 in2.2.1 fx fy tr
  obtain ⟨A,aa,_,da,la,prep,hit⟩ := v.1.1.1.1.2 (u^3) y r β b' ix pr' W vv bv bw
  have tv := (v.1.1.1.1.1.1.1.1 W vv bv).2
  have graph : range (d.chart.C ∘ fun t => (A t,f (A t))) = range d.Z := by
    rw [← eq]
    exact A.surjective.range_comp (fun t => d.chart.C (t,f t))
  have cv := self_subset_thickening pd (range (torusMap S w))
  have mer₀ : meridional (torusMap S w) (L • W) 0 = L*(2*π*β) := by
    unfold meridional
    simp_rw [Pi.smul_apply,bw]
    exact b'.period L 0
  have fam := jump_family d o sg st ex vv (cores 1 one_pos).outer af pf rad aa da la cv tv
    (original_range d inside o ak b' pr' vv cv bw graph (Persist.offset d y))
    (CoilControl.retained_irrational in2.1 fx) pl mer₀ in2.1 fx pc prep hit inside ak eq ins
    (sweep_cover d inside o ak b' pr' vv cv bw)
  have nz : β ≠ 0 := right_ne_zero_of_mul pb.ne'
  refine ⟨L,δ,u^3,y,r,β,g*u^2,W,pl,ml,pd,by positivity,scale,iy,pr',by positivity,pb,cur,
    sw,zero,fun φ => ?_,fun q l => (sep q l).1,⟨b',bw⟩,?_⟩
  · have e := (mer φ).1
    rw [show meridional (torusMap S w) (L • target p) φ = 0 from zero φ,sub_zero] at e
    exact e
  intro O op cov
  obtain ⟨C,ref,refeq,get⟩ := fam
  obtain ⟨ξ,pξ,dom⟩ := shell_domains o.in_domain o.2.2.2.2.1 ref.2.2.2.2.1 refeq
    (cores 1 one_pos).outer op cov
  obtain ⟨_,pγ,_,fr⟩ := get ξ pξ
  let f := fun x : ℝ => (d.k:ℝ)-x/(2*π)
  have tend : Tendsto f (𝓝 (Persist.offset d y)) (𝓝 y) := by
    have eq : f (Persist.offset d y) = y := by
      unfold f Persist.offset
      rw [mul_div_cancel_left₀ _ two_pi_pos.ne',sub_sub_cancel]
    simpa only [eq] using (show Continuous f by unfold f; fun_prop).tendsto (Persist.offset d y)
  intro bad
  obtain ⟨ω,hω,n⟩ := (fr.and_eventually (tend.eventually bad)).exists
  obtain ⟨ne,freq,Z,sh,tor,out,move,per,⟨seed⟩⟩ := hω
  have thin := ((dom tor.2.2.2.2.1 out move).2 univ (subset_univ _)).middle
  have fx := retained_offset d freq.1
  rw [Persist.offset,mul_div_cancel_left₀ _ two_pi_pos.ne'] at fx
  have irr := CoilControl.retained_irrational pγ fx
  apply n
  refine ⟨?_,irr,sweepR W Z ω d.k,sweepZ W Z ω d.k,sh.1,out,thin,tor.2.1 L pl,
    tor.2.2.2.2.2.1,per,⟨seed⟩,?_⟩
  · intro e
    apply ne
    rw [← e]
    unfold Persist.offset f
    rw [sub_sub_cancel,mul_div_cancel₀ _ two_pi_pos.ne']
  apply angled_drop sh.2 sw.1 sw.2.1 (field_tangent o L) _
    (field_line_tangent (tor.2.1 L pl) tor.2.2.2.2.1) pm pl (fun q => (ji q).1) pγ fx seed nz
  intro q
  obtain ⟨v,l,_,e,_⟩ := b'.flow q
  exact ⟨L • (v,l),by rw [map_smul,Pi.smul_apply,bw,e]⟩

end PlasmaLean.Circular.Construction.Flow
