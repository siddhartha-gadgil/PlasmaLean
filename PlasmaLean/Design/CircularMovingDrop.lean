/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGeometry

/-! # Prescribed pressure and current tolerance with a conditional cancelling return -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem moving_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∃ K δ N ε' E g : ℝ, 0 < K ∧ 0 < δ ∧ 0 < N ∧ 0 < ε' ∧ 0 < E ∧ 0 < g ∧
        ∃ (F : Flow p (2*π)) (d : SectionWitness F S w κ) (ρ : ℝ),
        0 < ρ ∧ cthickening ρ (range d.Z) ⊆ F.LaunchDomain ∧
        Persist.Stable (target p) (2*π) (thickening (min δ ε') (range (torusMap S w)))
          (cthickening ρ (range d.Z)) ∧
        ∃ (f : ℝ → ℝ) (r σ c : ℝ), Continuous f ∧ AnalyticOnNhd ℝ f univ ∧ Function.Periodic f (2*π) ∧
        range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
        band f r ⊆ Persist.strip d ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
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
            ∃ r d' β : ℝ, 0 < r ∧ 0 < d' ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              DropTraces d L μ P Q H (u^3) t x y r d' β δ N u ε' E g ∧
              let T := torusMap S w
              let U := thickening δ (range T)
              ∃ (a₁ : WindingTrace T (target p ∘ T) (u^3) x r β)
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
                ∃ Z : Label, AnalyticOnNhd ℝ Z univ ∧ (∀ q : Plane, a₁.A (Z q,q.2) = q.1) ∧
                (∀ q : Plane, Z (a₁.A q,q.2) = q.1) ∧
                (ReturnGeometry S w U V η (t-u^3) x y β d' Z →
                  CancellingReturn S w U (L • target p) V L μ P Q H x y β) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    drop_return_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,af,pf,eq,rad,ins,sg,pc,seed,?_⟩
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    r',d',β,pr',pd',pb,cur,tr⟩ := out μ P Q H τ M pm pq qh pt
  refine ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,fx,fy,rx,ry,lo,hi,sg',ky,xy,yx,
    r',d',β,pr',pd',pb,cur,tr,?_⟩
  obtain ⟨a₁,a₂,V,W,_,_,val,bw,sv,sw,norm,vv,bv,_,_,dist,_,_,_,_,zero,_⟩ := tr
  have scale : L^2*(t-u^3) = μ*(Q-H) := by linarith
  refine ⟨a₁,a₂,V,W,val,bw,sv,sw,vv,bv,dist,zero,?_,sub_pos.mpr lt,scale,?_⟩
  · intro φ
    unfold meridional
    simp_rw [Pi.smul_apply,val]
    exact a₁.period L φ
  obtain ⟨Z,az,right,left⟩ := labels a₁
  refine ⟨Z,az,right,left,?_⟩
  intro geo
  have data := geo.prepare in2.1 mx my as' o.2.2.2.2.1 a₁ a₂ val az right left
  apply data.solve in2.1 mx my sv.1 sv.2.1 (Stress.field_tangent o L) _ pm (fun q => (norm q).1) scale
  intro q
  obtain ⟨v',w'',_,tan,_⟩ := a₁.flow q
  exact ⟨L • (v',w''),by rw [map_smul,tan,Pi.smul_apply,val]⟩

end PlasmaLean.Circular.Construction.Flow
