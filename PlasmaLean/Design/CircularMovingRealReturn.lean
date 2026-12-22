/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingComparisonReturn
public import PlasmaLean.Design.CircularMovingRealStable
public import PlasmaLean.Design.CircularMovingRealCentral
public import PlasmaLean.Design.CircularMovingCommonLaunchBranch

/-! # A fixed range of real and complex metric coefficients -/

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

open MetricSheet

theorem achieved_real {K : ℝ → Map3} {G : Space → Space} {γ x t β u d α l : ℝ}
    {J : ℝ → Label} (hx : x ∈ retained γ 3) (pa : 0 < α) (pl : 0 < l) (pu : 0 < u)
    (pd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (mark : ∀ i ∈ threeWindow γ α x, ∃ h : MarkedSeed (K i) (G ∘ K i) i β, J i = h.F)
    (data : PeriodicData (threeWindow γ α x) (fun i => induced (K i) (G ∘ K i)) J l) :
    ∀ {R C : ℝ}, 0 < R → 0 < C → (induced (K x) (G ∘ K x)).RealBounds (J x) R C →
    ∃ N μ L s : ℝ,
      0 < μ ∧ 1 ≤ L ∧ 0 < s ∧ AchievedWindow K G γ x t β u d (R/2) (C+1) (min d (R/2/2)) N μ L s := by
  intro R C pR pC base
  have pρ := half_pos pR
  have pB : 0 < C+1 := by positivity
  have ma : x ∈ threeWindow γ α x := ⟨hx,by simp [pa.le]⟩
  obtain ⟨seed,e⟩ := mark x ma
  obtain ⟨ε,pe,real⟩ := data.real_stable pl ma seed rfl e pR base
  let δ := min α (min (ε/2) (min (u^2) (1/2)))
  have pos : 0 < δ := by unfold δ; positivity
  have lim : δ ≤ α ∧ δ ≤ ε/2 ∧ δ ≤ u^2 ∧ δ ≤ 1/2 := by
    simp only [← le_min_iff]
    exact le_rfl
  have sub : threeWindow γ δ x ⊆ threeWindow γ α x :=
    fun _ h => ⟨h.1,le_trans h.2 lim.1⟩
  have bd (y) (hy : y ∈ threeWindow γ δ x) :=
    real y ⟨sub hy,by
      rw [mem_ball,Real.dist_eq]
      exact lt_of_le_of_lt hy.2 (lt_of_le_of_lt lim.2.1 (half_lt_self pe))⟩
  have rest : PeriodicData (threeWindow γ δ x) (fun i => induced (K i) (G ∘ K i)) J l := by
    obtain ⟨⟨a,b,c,f⟩,p,q,z⟩ := data
    exact ⟨⟨a.restrict sub,b.restrict sub,c.restrict sub,f.restrict sub⟩,
      p.restrict sub,q.restrict sub,fun y hy => z y (sub hy)⟩
  have pr := lt_min pd (half_pos pρ)
  obtain ⟨s,N,μ,L,ps,pm,le,win⟩ :=
    sample_window (W := threeWindow γ δ x) ⟨x,hx,by simp [pos.le]⟩ (fun i hi => mark i (sub hi)) rest bd pl pρ pB pr ht
  exact ⟨N,μ,L,s,pm,le,ps,min_le_left _ _,δ,pos,
    lim.2.2.1,lim.2.2.2,win⟩

theorem real_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N d' r₀ : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧ 0 < d' ∧ 0 < r₀ ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      ∃ ρ₁ B r₁ : ℝ, 0 < ρ₁ ∧ 0 < B ∧ r₁ ∈ Ioc (0:ℝ) (ρ₁/2) ∧ r₁ ≤ d' ∧
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ η ∧
      ∀ γ' N₁ μ₁ L₁ s₁ : ℝ, 0 < γ' → γ' ≤ γ₀ → 0 < μ₁ → 1 ≤ L₁ → 0 < s₁ →
      ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
      ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
        L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧ t-u^3 ≤ 1 ∧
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
          (∃ N₂ μ₂ L₂ s₂ : ℝ,
            0 < μ₂ ∧ 1 ≤ L₂ ∧ 0 < s₂ ∧
            AchievedWindow A V γ' x (t-u^3) β u d' ρ₁ B r₁ N₂ μ₂ L₂ s₂) ∧
          (AchievedWindow A V γ' x (t-u^3) β u d' ρ₁ B r₁ N₁ μ₁ L₁ s₁ →
            CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,d',r',hh,hp,vac,ap,pη,pδ,pN,pd',pr',i,o,pair,cores,as',out⟩ :=
    comparison_return_construction ε he small
  refine ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,d',r',hh,hp,vac,ap,pη,pδ,pN,pd',pr',i,o,pair,cores,?_⟩
  obtain ⟨imm⟩ := o.immersed as'
  obtain ⟨R₀,C₀,pR,pC,control⟩ := real_central imm pr'
  let ρ₁ := R₀/2
  let B := C₀+1
  let r₁ := min d' (ρ₁/2)
  have pρ : 0 < ρ₁ := half_pos pR
  have pB : 0 < B := by unfold B; positivity
  have hr : r₁ ∈ Ioc (0:ℝ) (ρ₁/2) := ⟨lt_min pd' (half_pos pρ),min_le_right _ _⟩
  refine ⟨ρ₁,B,r₁,pρ,pB,hr,min_le_left _ _,?_⟩
  obtain ⟨γ₀,pγ,lγ,chooseScale⟩ := out ρ₁ B r₁ pρ pB hr
  refine ⟨γ₀,pγ,lγ,?_⟩
  intro γ' N₁ μ₁ L₁ s₁ pg' gd pμ pL ps₁ μ P Q H τ M pm pq qh pt
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,small',hu,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,A,s,α,l,J,sv,vv,bv,per,side,center,aligned,pα,pl',seeds,period,mov,_,sol⟩ :=
    chooseScale γ' N₁ μ₁ L₁ s₁ pg' gd pμ pL ps₁ μ P Q H τ M pm pq qh pt
  have ma : x ∈ retained γ' 3 := fun n hn k =>
    (div_le_div_of_nonneg_right (gd.trans lγ) (by positivity)).trans (mx n hn k)
  have central : (induced (A x) (V ∘ A x)).RealBounds
      (J x) R₀ C₀ := by
    obtain ⟨h,ej⟩ := seeds x ⟨ma,by simp [pα.le]⟩
    rw [ej]
    obtain ⟨a',Z,val',az,right,ax⟩ := aligned
    generalize A x = A₀ at h ax ⊢
    subst A₀
    have ev : V ∘ (torusMap S w ∘ relabel Z) = a'.X ∘ relabel Z := funext fun q => val' _
    clear ej
    revert h
    rw [ev]
    exact control a' az right hu le_rfl
  have ach := achieved_real ma pα pl' pu pd' ⟨(sub_pos.mpr lt).le,small'⟩ seeds period pR pC central
  exact ⟨L,pl,ml,u,t,pu,lt,e,h,small',x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,A,s,α,l,J,sv,vv,bv,per,side,center,aligned,pα,pl',seeds,period,mov,ach,sol⟩

end PlasmaLean.Circular.Construction.Flow
