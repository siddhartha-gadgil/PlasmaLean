/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWorkShell
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceFaces

/-! # Normal trace tests at the rigid and stationary edges -/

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

theorem Slice.still (h : Slice φ c P t) (d : Cut φ D E) {x : Space}
    (k : x ∉ E) : P t x = x := by
  have z := image_eq_zero_of_notMem_tsupport (f:=φ) (x:=x) (fun a => k (d.shell a))
  exact (h.low _ (by rw [z]; norm_num)).1

theorem Slice.fixed_gap (h : Slice φ c P t) (d : Cut φ D E) (W : Set Space) :
    P t '' (W \ E) = W \ E := by
  have e : EqOn (P t) id (W \ E) := fun _ a => h.still d a.2
  exact e.image_eq.trans (image_id _)

theorem Slice.first_test (h : Slice φ c P t) (d : Cut φ D E)
    {F : Plane → Space} (k : range F ⊆ closure D) (j : Joined F (P t) X Z) :
    Joined F (Homeomorph.refl _) (X ∘ P t) (Z ∘ P t) := by
  have e : P t ∘ F = fun z => F z + t • c := by
    funext z
    have a : φ (F z) = 1 := d.core (k (mem_range_self z))
    exact (h.high _ (by rw [a]; norm_num)).1
  intro z
  obtain ⟨v,b⟩ := j z
  rw [e,fderiv_add_const] at b
  exact ⟨v,b⟩

theorem Slice.last_test (h : Slice φ c P t) (d : Cut φ D E)
    {F : Plane → Space} (k : range F ⊆ Eᶜ) (j : Joined F (P t) Z V) :
    Joined F (Homeomorph.refl _) (Z ∘ P t) V := by
  have e : P t ∘ F = F := funext fun z => h.still d (k (mem_range_self z))
  intro z
  obtain ⟨v,b⟩ := j z
  rw [e,show P t (F z) = F z from congrFun e z] at b
  refine ⟨v,?_⟩
  change fderiv ℝ F z v = Z (P t (F z)) - V (F z)
  rwa [show P t (F z) = F z from congrFun e z]

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
