/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkShellStack

/-! # Magnetic walls with a full vacuum chart and the full three-region bulk limit along smooth paths in arbitrarily small vacuum neighborhoods at prescribed endpoint pressures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

theorem bulk_shell_endpoints (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
        ∃ i : CurvedFace, i.X = target p ∧ i.Y = W ∧ i.ω = y ∧ i.lower = r ∧
        i.Outward (core S w) ∧ range i.toTestFace.map = range K ∧ i.toTestFace.Realizes K (target p) W y r ∧
        ∃ᶠ x in 𝓝 y, x ≠ y ∧ Irrational x ∧ ∃ A c : ℝ → ℝ → ℝ,
          closure (core S w) ⊆ core A c ∧ Disjoint (range (torusMap A c)) (closure (core S w)) ∧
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
              CurvedStack S w A c U (L • target p) W L μ P Q H v j ∧
              BulkShellStack S w A c (L • target p) W L μ P Q H v j ∧
              let i := L*(2*π*β)/μ
              let e := L*(2*π*j)/μ
              i*(e-i) < 0 ∧ |i| < τ ∧ |e-i| ∈ Ioo 0 |i| ∧ |e| ∈ Ioo 0 |i| := by
  obtain ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,get⟩ :=
    curved_endpoints ε he small
  refine ⟨p,θ,a,b,ι,κ,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,ak,?_⟩
  intro μ P H M τ pm ph pt
  obtain ⟨δ,t,y,r,β,g,W,pd,pt',iy,pr,pg,sign,gap,tr,f,hx,hy,hw,hl,hr,hf,fr⟩ := get μ P H M τ pm ph pt
  have co := (cores 1 one_pos).outer
  obtain ⟨face,eq,side⟩ := f.oriented o.2.2.2.2.1 hr co.connected.nonempty co.compact
  have e := congrArg ClockFace.toTestFace eq
  refine ⟨δ,t,y,r,β,g,W,pd,pt',iy,pr,pg,sign,gap,tr,face,
    (congrArg TestFace.X e).trans hx,(congrArg TestFace.Y e).trans hy,
    (congrArg TestFace.ω e).trans hw,(congrArg ClockFace.lower eq).trans hl,
    side,by rwa [e],by rwa [e],fr.mono ?_⟩
  rintro x ⟨ne,ix,A,c,sh,dis,az,⟨seed⟩,v,d,iv,ret,nv,hd,go⟩
  refine ⟨ne,ix,A,c,sh,dis,az,⟨seed⟩,v,d,iv,ret,nv,hd,?_⟩
  intro Q qh close
  obtain ⟨qp,L,j,pos,large,scale,tor,zero,mi,mo,fi,s,cur⟩ := go Q qh close
  have orient := s.oriented_graph az pos co.connected.nonempty
  exact ⟨qp,L,j,pos,large,scale,tor,zero,mi,mo,fi,s,((orient.barriers s tor pos ret).shells s tor pos co.connected.nonempty).graphs tor pos |>.covered.reference pos |>.moved.mapped.trial pos |>.hodge.minimum.paths.bulk (s.plasma_paths fi),cur⟩

end PlasmaLean.Circular.Construction.Flow
