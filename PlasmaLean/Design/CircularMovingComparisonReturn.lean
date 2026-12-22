/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAchieved

/-! # A physical return family with common holomorphic data -/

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

open MetricData.RealBounds

theorem comparison_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N d' r₀ : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧ 0 < d' ∧ 0 < r₀ ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ ρ₁ B r₁ : ℝ, 0 < ρ₁ → 0 < B → r₁ ∈ Ioc (0:ℝ) (ρ₁/2) →
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ η ∧
      ∀ γ' N₁ μ₁ L₁ s₁ : ℝ, 0 < γ' → γ' ≤ γ₀ → 0 < μ₁ → 1 ≤ L₁ → 0 < s₁ →
      ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
      ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
        L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧ t-u^3 ≤ 1 ∧ u^3 ≤ 1 ∧
        ∃ x ∈ retained η 3, ∃ y ∈ retained η 3, u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
        |x-κ| < 2*u^2 ∧ |y-κ| < 1/4 ∧ ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
        let T := torusMap S w
        let U := thickening δ (range T)
        ∃ (V : Space → Space) (A : ℝ → Map3) (s α l : ℝ) (J : ℝ → Label),
          Sheet p S w V δ L μ P Q ∧ VacuumField U V ∧
          (∀ q ∈ U, ‖V q - target p q‖ ≤ u^2*N ∧
            ‖fderiv ℝ V q - fderiv ℝ (target p) q‖ ≤ u^2*N) ∧
          (∀ φ, meridional T (L • V) φ = L*(2*π*β)) ∧ s ≠ 0 ∧
          range (A x) = range T ∧
                  (∃ (a' : WindingTrace T (target p ∘ T) (u^3) x r₀ β) (Z : Label),
                    (∀ q, V (T q) = a'.X q) ∧ AnalyticOnNhd ℝ Z univ ∧
                    (∀ q : Plane, a'.A (Z q,q.2) = q.1) ∧ A x = T ∘ relabel Z) ∧ 0 < α ∧ 0 < l ∧
          (∀ i ∈ threeWindow γ' α x, ∃ h : MarkedSeed (A i) (V ∘ A i) i β, J i = h.F) ∧
          PeriodicData (threeWindow γ' α x) (fun i => induced (A i) (V ∘ A i)) J l ∧
          (∀ ξ : ℝ, 0 < ξ → ∀ᶠ i in 𝓝 x, i ∈ retained γ' 3 → 0 < s*(i-x) →
            C1Move (A x) (A i) ξ ∧ Disjoint (range (A i)) (closure (core S w))) ∧
          (∃ ρ₂ B₂ r₂ N₂ μ₂ L₂ s₂ : ℝ, 0 < ρ₂ ∧ 0 < B₂ ∧ r₂ ∈ Ioc (0:ℝ) (ρ₂/2) ∧
            0 < μ₂ ∧ 1 ≤ L₂ ∧ 0 < s₂ ∧
            AchievedWindow A V γ' x (t-u^3) β u d' ρ₂ B₂ r₂ N₂ μ₂ L₂ s₂) ∧
          (AchievedWindow A V γ' x (t-u^3) β u d' ρ₁ B r₁ N₁ μ₁ L₁ s₁ →
            CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    uniform_return_construction ε he small
  refine ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,d',r',hh,hp,vac,ap,in2.1,pδ,pN,pd',pr',i,o,pair,cores,as',?_⟩
  intro ρ₁ B r₁ pρ pB hr
  obtain ⟨γ₀,pγ,lγ,chooseScale⟩ := out ρ₁ B r₁ pρ pB hr
  refine ⟨γ₀,pγ,lγ,?_⟩
  intro γ' N₁ μ₁ L₁ s₁ pg' gd pμ pL ps₁ μ P Q H τ M pm pq qh pt
  have lg : γ' ≤ 1 := gd.trans (lγ.trans in2.2.1)
  obtain ⟨d₁,ζ,ed,rad',cap,pζ,make⟩ := choose_window (N := N₁) pρ pB pμ pL ps₁ pg' lg κ
  obtain ⟨Z,big⟩ := eventually_atTop.1 (moving_large (C := (1:ℝ)) pm pq qh one_pos pζ)
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr,a₁,a₂,V,W,val,bw,sv,sw,vv,bv,dist,zero,per,pos,eq',
    J₀,b₁,D₁,δ₁,Y,pb₁,pD₁,pδ₁,pin,s,side,center,aligned,mark,mov,sol⟩ :=
      chooseScale d₁ N₁ μ₁ L₁ (ed.le.trans gd) rad' cap pμ pL μ P Q H τ (max (max M Z) (max 1 (μ*(Q-H)))) pm pq qh pt
  obtain ⟨ml,ml'⟩ := max_lt_iff.mp ml
  obtain ⟨ml,ml''⟩ := max_lt_iff.mp ml
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp ml'
  have small' : t-u^3 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
    rw [eq',mul_one]
    exact l₂.le.trans (by nlinarith only [l₁])
  have ma : x ∈ retained d₁.γ 3 := by
    intro n hn k
    exact (div_le_div_of_nonneg_right (ed.le.trans (gd.trans lγ)) (by positivity)).trans (mx n hn k)
  have ok := (v.1.1.1.1.1.1.1.1.1 V vv bv).2
  obtain ⟨α,l,J,pα,pl',seeds,period⟩ :=
    pin.periodic_data mark vv cf ok d₁.hp pb₁ pD₁ pδ₁ ma
  rw [ed] at ma seeds period mov
  have ach := achieved_window ma pα pl' pu pd' ⟨pos.le,small'⟩ seeds period
  have tiny := (big L ml''.le u t x y pu e h xy yx).2.1
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,small',pow_le_one₀ pu.le (by nlinarith only [lo,ix]),x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,stripSurface d V Y,s,α,l,J,sv,vv,bv,per,side,center,aligned,pα,pl',seeds,period,mov,ach,?_⟩
  rintro ⟨le,δ',pd,du,ds,win⟩
  exact sol (make _ _ ix iy ⟨pos,small'⟩ tiny pd du ds le win)

end PlasmaLean.Circular.Construction.Flow
