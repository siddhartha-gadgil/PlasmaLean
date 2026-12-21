/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistAnnular

/-! # A common annular domain and invariant magnetic densities for the two pressure branches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem annular_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
        ∃ (f : ℝ → ℝ) (r σ c : ℝ), Continuous f ∧ Function.Periodic f (2*π) ∧
        range (fun x => d.chart.C (x,f x)) = range d.Z ∧ 0 < r ∧
        band f r ⊆ Persist.strip d ∧
        |σ| = 1 ∧ 0 < c ∧
        (∀ q ∈ band f r, c < σ * deriv (fun t => (d.chart.R (q.1,t)).1) q.2) ∧
        ∀ μ P Q H τ M : ℝ, 0 < μ → Q < P → H < Q → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u t : ℝ, 0 < u ∧ u^3 < t ∧
          L^2*u^3 = μ*(P-Q) ∧ L^2*t = μ*(P-H) ∧
          Annular d (band f r) σ c (thickening δ (range (torusMap S w))) (u^2*N) ∧
          Annular d (band f r) σ c (thickening ε' (range (torusMap S w))) (t*E) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ r d β : ℝ, 0 < r ∧ 0 < d ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              SeparatedTraces p S w L μ P Q H (u^3) t x y r d β δ N u ε' E g := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,U,σ,c,op,cov,sg,pc,seed,out⟩ :=
    twisting_return_construction ε he small
  have ins : U ⊆ Persist.strip d := by
    obtain ⟨L,_,_,u,t,_,_,_,_,tw,_,x,_,y,_,_,_,_,_,_,_,_,_,r,j,β,_,_,_,_,tr⟩ :=
      out 1 2 1 0 1 0 one_pos (by norm_num) one_pos one_pos
    obtain ⟨_,_,V,_,_,_,_,_,_,_,_,vv,bd,_⟩ := tr
    exact fun q hq => ((tw V vv bd).2 q hq).2.1
  obtain ⟨f,r,cf,pf,eq,rad,inc⟩ := annular_cover d op ins cov
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,pf,eq,rad,?_,sg,pc,?_,?_⟩
  · intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    simpa [Persist.strip] using ins hq
  · intro y hy
    obtain ⟨q,hq,k,rfl⟩ := inc hy
    exact seed_translate d (seed q hq) k
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w,rest⟩ := out μ P Q H τ M pm pq qh pt
  exact ⟨L,pl,ml,u,t,pu,lt,e,h,on_band d (band_open cf r) inc v,
    on_band d (band_open cf r) inc w,rest⟩

end PlasmaLean.Circular.Construction.Flow
