/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWorkRigid

/-! # Pullback of tests and virtual work along a shell motion -/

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
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.at_time (h : Slice φ c P t) : ContDiff ℝ 1 (P t) :=
  (show ContDiff ℝ 2 (P t) from
    h.regular.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)

theorem Slice.pull_test (h : Slice φ c P t) (a : TestOn (P t '' D) X) :
    TestOn D (X ∘ P t) := by
  intro x hx
  have y : P t x ∈ closure (P t '' D) := by
    rw [← (P t).image_closure]
    exact mem_image_of_mem _ hx
  exact (a _ y).comp x h.at_time.contDiffAt

theorem Slice.pull_work (h : Slice φ c P t) (s : Side D B) (a : TestOn (P t '' D) X)
    (μ p ρ γ : ℝ) :
    (∫ x in P t '' D, spatialWork B P μ p ρ γ t X x) =
      ∫ x in D, piolaWork B P μ p ρ γ t (X ∘ P t) x := by
  rw [piola_spatial s.md h.regular (fun x _ => h.positive x) _ _ _ _ _
    (fun x hx => (h.pull_test a x (subset_closure hx)).differentiableAt one_ne_zero),
    Function.comp_assoc,(P t).self_comp_symm,Function.comp_id]

theorem Slice.int (h : Slice φ c P t) (s : Side D B) (a : TestOn D X)
    (μ p ρ γ : ℝ) :
    IntegrableOn (piolaWork B P μ p ρ γ t X) D ∧ IntegrableOn (first X B (μ*p)) D :=
  ⟨piola_integrable h.regular (fun x _ => h.positive x) s.cp s.md (side_mem s) μ p ρ γ a,
    first_integrable s.cp s.md (side_mem s) (continuousOn_const (c:=μ*p)) a⟩

theorem pull_support {Q : Space ≃ₜ Space} (a : tsupport X ⊆ Q '' D) : tsupport (X ∘ Q) ⊆ D := by
  rw [tsupport,Function.support_comp_eq_preimage,← Q.preimage_closure]
  exact (preimage_mono a).trans (Q.injective.preimage_image D).le

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
