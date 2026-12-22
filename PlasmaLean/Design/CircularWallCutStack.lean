/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumCuts

/-! # Conservation of the exterior vacuum pairing in a curved stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Metric Stress PhaseData
open scoped Classical

theorem CurvedStack.cut_pairing {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ p q H x b : ℝ}
    (s : CurvedStack R z S w V F G L μ p q H x b)
    (ak : AnalyticOnNhd ℝ (torusMap S w) univ) :
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*b)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-H) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r b, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => H)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∀ (h : ℝ) (P Q : BoxPoint → Space) (Z Z' : BoxPoint → BoxPoint),
        Joins h U (fun y => K y.2) P → Joins h U (fun y => K y.2) Q →
        BoxFlux h Z → BoxFlux h Z' → SameCuts h Z Z' →
        chartPair h (L • W) P Z = chartPair h (L • W) Q Z' := by
  obtain ⟨δ,W,pd,_,_,_,vac,per,trace,_,_,_,eq⟩ := s
  refine ⟨δ,W,pd,vac,per,trace,eq,?_⟩
  obtain ⟨t,r,_,_,tr,tw⟩ := trace
  intro h P Q Z Z' jp jq wz wz' cuts
  exact vacuum_cuts tr ak L (fun y => congrArg (L • ·) (tw y)) vac jp jq wz wz' cuts

end PlasmaLean.Circular.Construction.Flow.Persist
