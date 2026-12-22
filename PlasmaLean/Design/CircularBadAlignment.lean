/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadContactOuter
public import PlasmaLean.Design.CircularBadContactInner

/-! # Both zero-current interfaces necessarily have a point of alignment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem alignment_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      ∀ μ P H M : ℝ, 0 < μ → H < P →
      ∃ (δ t y r : ℝ) (W : Space → Space), 0 < δ ∧ 0 < t ∧ Irrational y ∧ 0 < r ∧
        let K := torusMap S w
        let U := thickening δ (range K)
        (∃ tr : WindingTrace K (target p ∘ K) t y r 0, ∀ v, W (K v) = tr.X v) ∧
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
          AnalyticOnNhd ℝ (torusMap A c) univ ∧
          ∀ ξ : ℝ, 0 < ξ → ∃ L Q ν : ℝ, 0 < L ∧ M < L ∧ H < Q ∧ Q < P ∧ Q-H < ξ ∧
            L^2*t = μ*(P-Q) ∧ Irrational ν ∧ FieldTorus (L • W) A c x ∧
            ZeroPeriod K (L • target p) ∧ ZeroPeriod K (L • W) ∧
            ZeroPeriod (torusMap A c) (L • W) ∧
            (∃ q, ∃ l : ℝ, (L • target p) (K q) = l • (L • W) (K q) ∧ |l| < 1) ∧
            ContactStack S w A c U (L • target p) W L μ P Q H ν := by
  obtain ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,out⟩ :=
    endpoint_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,?_⟩
  intro μ P H M pm ph
  obtain ⟨δ,t,y,r,W,pd,pt,iy,pr,⟨tr,val⟩,fr⟩ := out μ P H M pm ph
  refine ⟨δ,t,y,r,W,pd,pt,iy,pr,⟨tr,val⟩,fr.mono ?_⟩
  rintro x ⟨ne,ix,A,c,inc,dis,az,get⟩
  refine ⟨ne,ix,A,c,inc,dis,az,?_⟩
  intro ξ px
  obtain ⟨L,Q,ν,pl,ml,hq,qp,tiny,eq,iv,tor,z₁,z₂,z₃,stack⟩ := get ξ px
  exact ⟨L,Q,ν,pl,ml,hq,qp,tiny,eq,iv,tor,z₁,z₂,z₃,
    stack_contact_inner o isOpen_thickening pl pt tr val z₁ z₂ stack,
    stack_contact_outer pm hq tor z₃ stack⟩

end PlasmaLean.Circular.Construction.Flow
