/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCurrentScale

/-! # A prescribed pressure jump with arbitrarily small nonzero sheet current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress

theorem small_current_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
      ∀ μ P Q τ M : ℝ, 0 < μ → Q < P → 0 < τ →
        ∃ L : ℝ, 0 < L ∧ M < L ∧ ∃ u : ℝ, 0 < u ∧ L^2*u^3 = μ*(P-Q) ∧
          ∃ x ∈ CoilControl.retained η 3, Irrational x ∧
            u^2 < |x-κ| ∧ |x-κ| < 2*u^2 ∧ 0 < κ*(x-κ) ∧
            ∃ r β : ℝ, 0 < r ∧ 0 < κ*β ∧ |L*(2*π*β)/μ| ∈ Ioo 0 τ ∧
              CurrentSheet p S w L μ P Q (u^3) x r β := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',_,
    r,c,C,pr,pc,_,branch⟩ := current_construction ε he small
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,ar,as',?_⟩
  intro μ P Q τ M pm pq pt
  have sq : Tendsto (fun v : ℝ => v^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using pow_pos (show 0 < v from hv) _
  obtain ⟨v,⟨pick,L,pl,ml,e,smallL⟩,pv⟩ := (((sq.eventually branch).and
    (current_scale (C := C) pm pq pt M)).and self_mem_nhdsWithin).exists
  change 0 < v at pv
  obtain ⟨x,mx,ix,lo,hi,sg,β,bg,bl,bh,A,⟨δ,pd,V,vv,_,val,_⟩,period⟩ := pick
  have nz := abs_pos.mp (lt_trans (by positivity) bl)
  refine ⟨L,pl,ml,v^2,by positivity,e,x,mx,ix,lo,hi,sg,r,β,pr,bg,smallL β nz bh,
    A,δ,V,pd,val,winding_balance hh o (cores L pl).outer A pd vv val pm e,seed_period o hh L,?_⟩
  intro y
  simp only [Pi.smul_apply,val]
  exact period L y

end PlasmaLean.Circular.Construction.Flow
