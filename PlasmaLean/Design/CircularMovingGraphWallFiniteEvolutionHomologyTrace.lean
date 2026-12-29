/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyShell

/-! # Tangential trace of each weighted virtual velocity -/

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

theorem Slice.first_test (h : Slice φ k P t) (d : Cut φ D E)
    {F : Plane → Space} (r : range F ⊆ closure D) (j : Joined F (P t) X Z) :
    Joined F (Homeomorph.refl _) (adjust φ (a k t) (X ∘ P t))
      (adjust φ (a k t) (Z ∘ P t)) := by
  have u (z) : 25/32 < φ (F z) := by
    rw [d.core (r (mem_range_self z))]
    norm_num
  have e : P t ∘ F = a k t • F := funext fun z => (h.high _ (u z)).1
  intro z
  obtain ⟨v,b⟩ := j z
  rw [e,fderiv_const_smul_field,Pi.smul_apply] at b
  change a k t • (fderiv ℝ F z v) = _ at b
  refine ⟨((a k t)⁻¹^2 * a k t) • v,?_⟩
  change fderiv ℝ F z _ = multiplier φ (a k t) (F z) • X (P t (F z)) -
    multiplier φ (a k t) (F z) • Z (P t (F z))
  rw [Homology.high (u z),map_smul,← smul_sub,← b,smul_smul]

theorem Slice.last_test (h : Slice φ k P t) (d : Cut φ D E)
    {F : Plane → Space} (r : range F ⊆ Eᶜ) (j : Joined F (P t) Z V) :
    Joined F (Homeomorph.refl _) (adjust φ (a k t) (Z ∘ P t)) V := by
  have e : P t ∘ F = F := funext fun z => h.still d (r (mem_range_self z))
  intro z
  have w : φ (F z) = 0 := image_eq_zero_of_notMem_tsupport
    (fun m => r (mem_range_self z) (d.shell m))
  have g : φ (F z) < 7/32 := by rw [w]; norm_num
  obtain ⟨v,b⟩ := j z
  rw [e,show P t (F z) = F z from congrFun e z] at b
  refine ⟨v,?_⟩
  change fderiv ℝ F z v = multiplier φ (a k t) (F z) • Z (P t (F z)) - V (F z)
  rwa [Homology.low g,one_smul,show P t (F z) = F z from congrFun e z]

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
