/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCollar

/-! # Integrable pullbacks of two independently varied test fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Homology

open Drift

variable {φ : Space → ℝ} {k : ℝ} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.pull_test (h : Slice φ k P t) (a : TestOn (P t '' D) X) :
    TestOn D (X ∘ P t) := by
  intro x hx
  have y : P t x ∈ closure (P t '' D) := by
    rw [← (P t).image_closure]
    exact mem_image_of_mem _ hx
  exact (a _ y).comp x h.at_time.contDiffAt

theorem Slice.pull_work (h : Slice φ k P t) (s : Side D B) (a : TestOn (P t '' D) X)
    (μ p ρ γ : ℝ) :
    (∫ x in P t '' D, spatialWork B P μ p ρ γ t X x) =
      ∫ x in D, piolaWork B P μ p ρ γ t (X ∘ P t) x := by
  rw [piola_spatial s.md h.regular (fun x _ => h.positive x) _ _ _ _ _
    (fun x hx => (h.pull_test a x (subset_closure hx)).differentiableAt one_ne_zero),
    Function.comp_assoc,(P t).self_comp_symm,Function.comp_id]

theorem Slice.test (h : Slice φ k P t) {U : Set Space} (d : Cut φ D E)
    (z : TestOn (P t '' U) X) : TestOn U (adjust φ (a k t) (X ∘ P t)) :=
  fun x hx => (multiplier_smooth d _).contDiffAt.smul (h.pull_test z x hx)

theorem Slice.integrals (h : Slice φ k P t) {U : Set Space} (d : Cut φ D E)
    (s : Side U B) (z : TestOn (P t '' U) X) (μ p ρ : ℝ) :
    IntegrableOn (piolaWork B P μ p ρ (4/3) t (X ∘ P t)) U ∧
    IntegrableOn (first (adjust φ (a k t) (X ∘ P t)) B (μ*p)) U :=
  ⟨piola_integrable h.regular (fun x _ => h.positive x) s.cp s.md (side_mem s)
    μ p ρ _ (h.pull_test z),first_integrable s.cp s.md (side_mem s)
      (continuousOn_const (c:=μ*p)) (h.test d z)⟩

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
