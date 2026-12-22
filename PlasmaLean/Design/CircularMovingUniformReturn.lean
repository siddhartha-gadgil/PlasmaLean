/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingUniform
public import PlasmaLean.Design.CircularMovingSweepGuard

/-! # Analytic inputs on a fixed strip for physical shells -/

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

theorem uniform_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g d' r₀ : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧ 0 < d' ∧ 0 < r₀ ∧
        ∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ) (ρ : ℝ),
        0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Persist.Stable (target p) (2*π) (thickening (min δ ε') (range (torusMap S w)))
          (cthickening ρ (range d.Z)) ∧
        ∃ (f : ℝ → ℝ) (r σ c : ℝ), Continuous f ∧ AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (2*π) ∧
        range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
        band f r ⊆ Persist.strip d ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
        ∀ ρ₁ B r₁ : ℝ, 0 < ρ₁ → 0 < B → r₁ ∈ Ioc (0:ℝ) (ρ₁/2) →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ η ∧
        ∀ (d₁ : Settings) (N₁ μ₁ L₁ : ℝ), d₁.γ ≤ γ₀ → d₁.ρ = 4 →
          d₁.r ≤ radius ρ₁ B → 0 < μ₁ → 1 ≤ L₁ →
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          LipschitzBranch d f r σ c (thickening δ (range (torusMap S w))) (u^2*N) ∧
          LipschitzBranch d f r σ c (thickening ε' (range (torusMap S w))) (t*E) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            |x-κ| < 1/4 ∧ |y-κ| < 1/4 ∧
            Persist.offset d x / (2*π) ∈ CoilControl.retained η 3 ∧
            Persist.offset d y / (2*π) ∈ CoilControl.retained η 3 ∧
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ β : ℝ, 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              DropTraces d L μ P Q H (u^3) t x y r₀ d' β δ N u ε' E g ∧
              let T := torusMap S w
              let U := thickening δ (range T)
              ∃ (a₁ : WindingTrace T (target p ∘ T) (u^3) x r₀ β)
                (a₂ : WindingTrace T (target p ∘ T) t y d' 0) (V W : Space → Space),
                (∀ q, V (T q) = a₁.X q) ∧ (∀ q, W (T q) = a₂.X q) ∧
                Sheet p S w V δ L μ P Q ∧ Sheet p S w W ε' L μ P H ∧
                VacuumField U V ∧
                (∀ q ∈ U, ‖V q - target p q‖ ≤ u^2*N ∧
                  ‖fderiv ℝ V q - fderiv ℝ (target p) q‖ ≤ u^2*N) ∧
                (∀ q (l : ℝ), g*u^2 ≤ ‖V (T q) - l • target p (T q)‖ ∧
                  g*u^2 ≤ ‖V (T q) - l • W (T q)‖) ∧
                ZeroPeriod T (L • target p) ∧ (∀ φ, meridional T (L • V) φ = L*(2*π*β)) ∧
                0 < t-u^3 ∧ L^2*(t-u^3) = μ*(Q-H) ∧
                ∃ (J₀ : ℝ ≃o ℝ) (b₁ D₁ δ₁ : ℝ) (Y : ℝ → ℂ → Angles),
                  0 < b₁ ∧ 0 < D₁ ∧ 0 < δ₁ ∧
                  PinnedStrip (lifted d (back V (2*π))) J₀ f (Persist.offset d x) d₁.γ r b₁ D₁ δ₁ Y ∧
                  let A := stripSurface d V Y
                  ∃ s : ℝ, s ≠ 0 ∧
                  range (A x) = range T ∧
                  (∃ (a' : WindingTrace T (target p ∘ T) (u^3) x r₀ β) (Z : Label),
                    (∀ q, V (T q) = a'.X q) ∧ AnalyticOnNhd ℝ Z univ ∧
                    (∀ q : Plane, a'.A (Z q,q.2) = q.1) ∧ A x = T ∘ relabel Z) ∧
                  (∀ᶠ l in 𝓝 x, l ∈ retained d₁.γ 3 → Nonempty (MarkedSeed (A l) (V ∘ A l) l β)) ∧
                  (∀ ξ : ℝ, 0 < ξ → ∀ᶠ l in 𝓝 x, l ∈ retained d₁.γ 3 → 0 < s*(l-x) →
                    C1Move (A x) (A l) ξ ∧ Disjoint (range (A l)) (closure (core S w))) ∧
                  (UniformWindow A V d₁ (t-u^3) x y β d' u ρ₁ B r₁ N₁ μ₁ L₁ →
                    CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    analytic_return_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,d',r',pk,pδ,pN,pε,pE,pg,pd',pr',F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,?_⟩
  intro ρ₁ B r₁ pρ pB hr
  have pm' : 0 < lower ρ₁ B := by unfold lower; positivity
  have pM' : 0 < upper B r₁ := by have := hr.1; unfold upper; positivity
  obtain ⟨γ₀,pγ,lγ,chooseScale⟩ := out (1/upper B r₁) (1/lower ρ₁ B) _ _ (by positivity) pm' pM'
  refine ⟨γ₀,pγ,lγ,?_⟩
  intro d₁ N₁ μ₁ L₁ gd rad' cap pμ pL μ P Q H τ M pm pq qh pt
  obtain ⟨A,pa,make⟩ := uniform_window N₁ pμ pL
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr,a₁,a₂,V,W,val,bw,sv,sw,vv,bv,dist,zero,per,pos,eq',
    J₀,b₁,D₁,δ₁,Y,pb₁,pD₁,pδ₁,pin,s,side,center,aligned,mark,mov,sol⟩ :=
      chooseScale d₁ A A A gd pa.le μ P Q H τ (max M (max 1 (μ*(Q-H)))) pm pq qh pt
  obtain ⟨ml,ml'⟩ := max_lt_iff.mp ml
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp ml'
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    β,pb,cur,tr,a₁,a₂,V,W,val,bw,sv,sw,vv,bv,dist,zero,per,pos,eq',
    J₀,b₁,D₁,δ₁,Y,pb₁,pD₁,pδ₁,pin,s,side,center,aligned,mark,mov,?_⟩
  have small' : t-u^3 ≤ 1 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pl)
    rw [eq',mul_one]
    exact l₂.le.trans (by nlinarith)
  have ma : x ∈ retained d₁.γ 3 := by
    intro n hn k
    exact (div_le_div_of_nonneg_right (gd.trans lγ) (by positivity)).trans (mx n hn k)
  exact fun win => sol (make _ _ _ rad' cap pρ pB hr ⟨pos,small'⟩ ma win)

end PlasmaLean.Circular.Construction.Flow
