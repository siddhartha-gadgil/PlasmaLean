/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallStraightEndpoints
public import PlasmaLean.Design.CircularThinFrameEndpoints

/-! # Arbitrarily thin first annuli in straight endpoints -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem thin_straight_endpoints (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ μ P H M τ : ℝ, 0 < μ → H < P → 0 < τ →
      ∃ (δ t y r β g : ℝ) (W : Space → Space),
        0 < δ ∧ 0 < t ∧ Irrational y ∧ 0 < r ∧
        0 < g ∧ 0 < κ*β ∧
        let K := torusMap S w
        let U := thickening δ (range K)
        (∀ q (l : ℝ), g ≤ ‖W (K q) - l • target p (K q)‖) ∧
        (∃ tr : WindingTrace K (target p ∘ K) t y r β, ∀ v, W (K v) = tr.X v) ∧
        ∃ i : TestFace, i.Realizes K (target p) W y r ∧
        ∀ O : Set Space, IsOpen O → range K ⊆ O →
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
          closure (core A c) \ core S w ⊆ O ∧
          AnalyticOnNhd ℝ (torusMap A c) univ ∧
          Nonempty (MarkedSeed (torusMap A c) (W ∘ torusMap A c) x β) ∧
          ∃ v Δ : ℝ, Irrational v ∧
            (∃ γ : ℝ, 0 < γ ∧ v ∈ CoilControl.retained γ 3) ∧ v ≠ x ∧ 0 < Δ ∧
            ∀ Q : ℝ, H < Q → Q-H < Δ → Q < P ∧
            ∃ L j : ℝ, 0 < L ∧ M < L ∧ L^2*t = μ*(P-Q) ∧
              FieldTorus (L • W) A c x ∧ ZeroPeriod K (L • target p) ∧
              (∀ φ, meridional K (L • W) φ = L*(2*π*β)) ∧
              (∀ φ, meridional (torusMap A c) (L • W) φ = L*(2*π*β)) ∧
              WallFrame K (target p ∘ K) (W ∘ K) ∧
              StraightStack S w A c U (L • target p) W L μ P Q H v j ∧
              let i := L*(2*π*β)/μ
              let e := L*(2*π*j)/μ
              i*(e-i) < 0 ∧ |i| < τ ∧ |e-i| ∈ Ioo 0 |i| ∧ |e| ∈ Ioo 0 |i| := by
  obtain ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,get⟩ :=
    thin_framed_endpoints ε he small
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,?_⟩
  intro μ P H M τ pm ph pt
  obtain ⟨δ,t,y,r,β,g,W,pd,pt',iy,pr,pg,sign,gap,⟨tr,val⟩,fr⟩ := get μ P H M τ pm ph pt
  have base : ∃ i : TestFace, i.Realizes (torusMap S w) (target p) W y r := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,_,_,_,hd,go⟩ := (fr univ isOpen_univ (subset_univ _)).exists
    obtain ⟨Q,hq,qd⟩ := exists_between (show H < H+d by linarith)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,fi,s,_⟩ := go Q hq (by linarith)
    obtain ⟨_,_,_,dom,_⟩ := s
    refine straight_face dom.inner ak ?_ tr pr iy val fi
    exact fun q hq => (target_analytic p (dom.inside (mem_range_self q)).1).comp (ak q hq)
  obtain ⟨face,realized⟩ := base
  refine ⟨δ,t,y,r,β,g,W,pd,pt',iy,pr,pg,sign,gap,⟨tr,val⟩,face,realized,?_⟩
  intro O op sub
  apply (fr O op sub).mono
  rintro x ⟨ne,ix,A,c,sh,dis,thin,az,⟨seed⟩,v,d,iv,ret,nv,hd,go⟩
  refine ⟨ne,ix,A,c,sh,dis,thin,az,⟨seed⟩,v,d,iv,ret,nv,hd,?_⟩
  intro Q qh close
  obtain ⟨qp,L,j,pos,large,scale,tor,zero,mi,mo,fi,s,cur⟩ := go Q qh close
  obtain ⟨_,fo⟩ := straight_stack ak tr val pr iy iv seed fi s
  exact ⟨qp,L,j,pos,large,scale,tor,zero,mi,mo,fi,fo,cur⟩

end PlasmaLean.Circular.Construction.Flow
