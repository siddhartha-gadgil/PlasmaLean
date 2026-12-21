/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLiftDensity

/-! # Analytic invariant densities for the selected pair of return maps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

theorem SectionWitness.reduce_density {p : Poly} {F : Flow p (2*π)}
    {R z : ℝ → ℝ → ℝ} {ι : ℝ} (d : SectionWitness F R z ι) :
    ∃ (τ s r : ℝ) (E : Plane → Plane), CircleInput τ s r E ∧ Nonempty (PreservedDensity (twistStep τ s E)) ∧
      s^2 * |τ| < 1/4 ∧ d.Ω = shift τ s r ∧
      (AnalyticCircle τ s r E → d.Competitor) := by
  obtain ⟨A,B,τ,s,r,l,ha,hb,ht,hs,tiny,hf,om,lo,hi,step,coord⟩ := d.polar
  refine ⟨τ,s,r,l.E,⟨ht,hs,hf,l.sm,l.meets,l.error_analytic ha hb ht hs,l.finite r hf⟩,l.density ha hb ht hs,tiny,om,?_⟩
  exact fun sol => d.competitor_of_circle ⟨A,B,τ,s,r,l,hf,om,lo,hi,step,coord,sol⟩

open PhaseData

theorem density_germ_reduction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
    ∃ (p : Poly) (θ a b ι κ γ η : ℝ) (R z S w : ℝ → ℝ → ℝ),
      IsHarmonic p ∧ Seed.Fits p ∧ VacuumField domain (target p) ∧ 0 < a ∧
      IrrationalTorus p R z ι ∧ IrrationalTorus p S w κ ∧ PairC1 p R z S w ι κ ∧
      (∀ L : ℝ, 0 < L → NestedCores (L • target p) R z S w a b ε) ∧
      WidthPair p θ a ∧
      (0 < γ ∧ γ ≤ 1 ∧ ι ∈ CoilControl.retained (2*γ) 1) ∧
      (0 < η ∧ η ≤ 1 ∧ κ ∈ CoilControl.retained (2*η) 1) ∧
      ∃ F : Flow p (2*π), ∃ d : SectionWitness F R z ι, ∃ e : SectionWitness F S w κ,
      (∀ x, d.Z x ∈ F.LaunchDomain) ∧ (∀ x, e.Z x ∈ F.LaunchDomain) ∧
      F.FlowAnalytic ∧ (∀ y ∈ F.LaunchDomain, AnalyticAt ℝ F.returnMap y) ∧
      ∃ (τ s r σ t u : ℝ) (E G : Plane → Plane),
      CircleInput τ s r E ∧ CircleInput σ t u G ∧ d.Ω = shift τ s r ∧ e.Ω = shift σ t u ∧
      Nonempty (PreservedDensity (twistStep τ s E)) ∧ Nonempty (PreservedDensity (twistStep σ t G)) ∧
      s^2 * |τ| < 1/4 ∧ t^2 * |σ| < 1/4 ∧
      ∃ (g : InvariantGraph τ s r E) (j : InvariantGraph σ t u G),
      g.Regular ∧ j.Regular ∧
      ((∃ x, AnalyticAt ℝ g.X x) → (∃ y, AnalyticAt ℝ j.X y) →
        AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
        JointDrops p R z S w ι κ γ η) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,
    fl,ret,go⟩ := analytic_flow_construction ε he small
  obtain ⟨τ,s,r,E,inner,da,sa,di,ci⟩ := d.reduce_density
  obtain ⟨σ,t,u,G,outer,db,sb,eo,co⟩ := e.reduce_density
  obtain ⟨g⟩ := inner.graph
  obtain ⟨j⟩ := outer.graph
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,
    fl,ret,τ,s,r,σ,t,u,E,G,inner,outer,di,eo,da,db,sa,sb,g,j,g.regular inner,j.regular outer,?_⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  have a := ci (g.analytic_circle (g.propagate inner hx))
  have b := co (j.analytic_circle (j.propagate outer hy))
  exact ⟨d.upgrade ds fl a,e.upgrade es fl b,go a b⟩

end PlasmaLean.Circular.Construction.Flow
