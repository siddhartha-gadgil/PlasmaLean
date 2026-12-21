/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressPair
public import PlasmaLean.Design.CircularStressRealized

/-! # Separate weak equilibria with two prescribed jumps at one common amplitude -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress

theorem sheet_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ μ P Q S₀ M : ℝ, 0 < μ → Q < P → S₀ < Q →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ t u : ℝ, 0 < t ∧ 0 < u ∧
        L^2*t = μ*(P-Q) ∧ L^2*u = μ*(Q-S₀) ∧
        (∃ x ∈ CoilControl.patch ι (2*γ) 1, Irrational x ∧
          ∃ r : ℝ, 0 < r ∧ Realized p R z L μ P Q t x r) ∧
        (∃ y ∈ CoilControl.patch κ (2*η) 1, Irrational y ∧
          ∃ s : ℝ, 0 < s ∧ Realized p S w L μ Q S₀ u y s) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',
    r,pr,s,ps,T,mt,pt,ht,go⟩ := vacuum_collar_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',?_⟩
  intro μ P Q S₀ M pm pq qs
  obtain ⟨L,pl,ml,t,it,u,iu,et,eu⟩ := paired_scale mt pt ht pm pq qs M
  obtain ⟨x,mx,ix,A⟩ := (go t it).1
  obtain ⟨y,my,iy,B⟩ := (go u iu).2
  exact ⟨L,pl,ml,t,u,pt it,pt iu,et,eu,
    ⟨x,mx,ix,r,pr,realize hh i (cores L pl).inner ar A pm et⟩,
    ⟨y,my,iy,s,ps,realize hh o (cores L pl).outer as' B pm eu⟩⟩

end PlasmaLean.Circular.Construction.Flow
