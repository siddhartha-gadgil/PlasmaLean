/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidConstruction
public import PlasmaLean.Design.CircularPicardComplex

/-! # Analytic magnetic flow and pressure selection from comparison curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData

theorem analytic_flow_construction (ε : ℝ) (he : 0 < ε) (small : ε < 1) :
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
      (d.Competitor → e.Competitor →
        JointDrops p R z S w ι κ γ η) := by
  obtain ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,go⟩ :=
    section_construction ε he small
  exact ⟨p,θ,a,b,ι,κ,γ,η,R,z,S,w,hh,hp,vac,ap,i,o,pair,cores,width,in1,in2,F,d,e,ds,es,
    F.flow_analytic,F.return_analytic,go F.flow_analytic⟩

end PlasmaLean.Circular.Construction.Flow
