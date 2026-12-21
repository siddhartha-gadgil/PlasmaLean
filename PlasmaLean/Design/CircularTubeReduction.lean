/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTubeApproximation

/-! # Analytic interfaces and joint pressure traces from analytic approximations of the finite graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData RotationSeries

theorem approximation_reduction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
      ∃ (D : PreservedDensity (twistStep τ s E)) (D' : PreservedDensity (twistStep σ t G)),
      CollarExact D ∧ CollarExact D' ∧
      ∃ (g : InvariantGraph τ s r E) (j : InvariantGraph σ t u G),
      g.Regular ∧ j.Regular ∧
      ∃ (P Q : Angles → Angles) (u₁ u₂ : Angles → ℂ) (δ δ' : ℝ),
      Extension g P u₁ ∧ Extension j Q u₂ ∧ 0 < δ ∧ 0 < δ' ∧
      (Approximation g P δ → Approximation j Q δ' →
        AnalyticOnNhd ℝ (torusMap R z) univ ∧ AnalyticOnNhd ℝ (torusMap S w) univ ∧
        JointDrops p R z S w ι κ γ η) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,
    fl,ret,go⟩ := analytic_flow_construction ε he small
  obtain ⟨τ,s,r,E,inner,⟨da⟩,sa,di,ci⟩ := d.reduce_density
  obtain ⟨σ,t,u,G,outer,⟨db⟩,sb,eo,co⟩ := e.reduce_density
  obtain ⟨g⟩ := inner.graph
  obtain ⟨j⟩ := outer.graph
  obtain ⟨P,q,h⟩ := extension_exists g inner da
  obtain ⟨Q,k,l⟩ := extension_exists j outer db
  obtain ⟨δ,pδ,ai⟩ := h.threshold inner
  obtain ⟨δ',pδ',ao⟩ := l.threshold outer
  refine ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,
    fl,ret,τ,s,r,σ,t,u,E,G,inner,outer,di,eo,da,db,g.exact_collar inner sa da,
    j.exact_collar outer sb db,g,j,g.regular inner,j.regular outer,
    P,Q,q,k,δ,δ',h,l,pδ,pδ',?_⟩
  intro ha hb
  have a := ci (ai ha)
  have b := co (ao hb)
  exact ⟨d.upgrade ds fl a,e.upgrade es fl b,go a b⟩

end PlasmaLean.Circular.Construction.Flow
