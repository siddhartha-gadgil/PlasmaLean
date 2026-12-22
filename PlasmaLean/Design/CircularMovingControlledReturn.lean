/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingRealReturn
public import PlasmaLean.Design.CircularMovingControlledAchieved
public import PlasmaLean.Design.CircularMovingControlledExists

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

theorem controlled_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (ι κ η : ℝ) (R z S w : ℝ → ℝ → ℝ) (a b δ N d' r₀ : ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧ 0 < η ∧ 0 < δ ∧ 0 < N ∧ 0 < d' ∧ 0 < r₀ ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      ∃ ρ₁ B r₁ : ℝ, 0 < ρ₁ ∧ 0 < B ∧ r₁ ∈ Ioc (0:ℝ) (ρ₁/2) ∧ r₁ ≤ d' ∧
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ η ∧
      ∀ γ' N₁ b₁ : ℝ, 0 < γ' → γ' ≤ γ₀ → 1 ≤ N₁ → 0 < b₁ →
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
          (∃ b₂ N₂ : ℝ, 0 < b₂ ∧ 1 ≤ N₂ ∧
            ControlledData (threeWindow γ' α x) (fun i => induced (A i) (V ∘ A i)) J b₂ N₂) ∧
          ((∃ a' : ℝ, 0 < a' ∧ a' ≤ α ∧
            ControlledData (threeWindow γ' a' x) (fun i => induced (A i) (V ∘ A i)) J b₁ N₁) →
            CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,d',r',hh,hp,vac,ap,pη,pδ,pN,pd',pr',i,o,pair,cores,as',out⟩ :=
    comparison_return_construction ε he small
  refine ⟨p,ι,κ,η,R,z,S,w,a,b,δ,N,d',r',hh,hp,vac,ap,pη,pδ,pN,pd',pr',i,o,pair,cores,?_⟩
  obtain ⟨imm⟩ := o.immersed as'
  obtain ⟨R₀,C₀,pR,pC,control⟩ := real_central imm pr'
  let ρ₁ := R₀/2
  let B := 2*C₀
  let r₁ := min d' (ρ₁/2)
  have pρ : 0 < ρ₁ := half_pos pR
  have pB : 0 < B := by unfold B; positivity
  have hr : r₁ ∈ Ioc (0:ℝ) (ρ₁/2) := ⟨lt_min pd' (half_pos pρ),min_le_right _ _⟩
  refine ⟨ρ₁,B,r₁,pρ,pB,hr,min_le_left _ _,?_⟩
  obtain ⟨γ₀,pγ,lγ,chooseScale⟩ := out ρ₁ B r₁ pρ pB hr
  refine ⟨γ₀,pγ,lγ,?_⟩
  intro γ' N₁ b₁ pg' gd pL pb₁ μ P Q H τ M pm pq qh pt
  obtain ⟨s₁,μ₁,ps₁,_,pμ,run⟩ := controlled_achieved pb₁ pρ pB hr.1 pL
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,small',hu,x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,A,s,α,l,J,sv,vv,bv,per,side,center,aligned,pα,pl',seeds,period,mov,_,sol⟩ :=
    chooseScale γ' N₁ μ₁ N₁ s₁ pg' gd pμ pL ps₁ μ P Q H τ M pm pq qh pt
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
  have ach := control_exists period pl' ⟨x,ma,by simp [pα.le]⟩
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,small',x,mx,y,my,xy,yx,hi,iy,β,pb,cur,
    V,A,s,α,l,J,sv,vv,bv,per,side,center,aligned,pα,pl',seeds,period,mov,ach,?_⟩
  rintro ⟨a',pa,le,data⟩
  apply sol
  apply run ma pa pu (min_le_left _ _) ⟨(sub_pos.mpr lt).le,small'⟩
    (fun i hi => seeds i ⟨hi.1,hi.2.trans le⟩) data
  rw [show 2*ρ₁ = R₀ by unfold ρ₁; ring, show B/2 = C₀ by unfold B; ring]
  exact central

end PlasmaLean.Circular.Construction.Flow
