/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistMarking

/-! # Exact signed angular shifts for both pressure branches for the two pressure branches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem marked_return_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
          MarkedBranch d f r σ c (thickening δ (range (torusMap S w))) (u^2*N) ∧
          MarkedBranch d f r σ c (thickening ε' (range (torusMap S w))) (t*E) ∧
          ∃ x ∈ CoilControl.retained η 3, ∃ y ∈ CoilControl.retained η 3,
            |x-κ| < 1/4 ∧ |y-κ| < 1/4 ∧
            Persist.offset d x / (2*π) ∈ CoilControl.retained η 3 ∧
            Persist.offset d y / (2*π) ∈ CoilControl.retained η 3 ∧
            Irrational x ∧ Irrational y ∧ u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧
            0 < κ*(x-κ) ∧ |y-κ| < K*t ∧ u^2/2 < |x-y| ∧ |x-y| < 3*u^2 ∧
            ∃ r d β : ℝ, 0 < r ∧ 0 < d ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              SeparatedTraces p S w L μ P Q H (u^3) t x y r d β δ N u ε' E g := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,pf,eq,rad,ins,sg,pc,seed,out⟩ :=
    central_return_construction ε he small
  have inside (x) : d.Z x ∈ F.LaunchDomain := sub (self_subset_cthickening _ (mem_range_self x))
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    K,δ,N,ε',E,g,pk,pδ,pN,pε,pE,pg,F,d,ρ,pr,sub,stable,f,r,σ,c,cf,(profile d rad pf eq ins).1,pf,eq,rad,ins,sg,pc,seed,?_⟩
  intro μ P Q H τ M pm pq qh pt
  obtain ⟨M',enough⟩ := pressure_small (by norm_num : (0:ℝ) < 1/4) 2 K (μ*(P-Q)) (μ*(P-H))
  obtain ⟨L,pl,ml,u,t,pu,lt,e,h,v,w',x,mx,y,my,ix,iy,lo,hi,sg',near,rest⟩ :=
    out μ P Q H τ (max M M') pm pq qh pt
  obtain ⟨m,n⟩ := max_lt_iff.mp ml
  obtain ⟨a₁,a₂⟩ := enough L u t n pu (lt_trans (by positivity) lt) e h
  exact ⟨L,pl,m,u,t,pu,lt,e,h,
    mark_branch d inside o as' pf eq rad ins (self_subset_thickening pδ _) v,
    mark_branch d inside o as' pf eq rad ins (self_subset_thickening pε _) w',x,mx,y,my,
    by linarith,by linarith,retained_offset d mx,retained_offset d my,
    ix,iy,lo,hi,sg',near,rest⟩

end PlasmaLean.Circular.Construction.Flow
