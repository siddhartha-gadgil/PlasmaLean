/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorBalance

/-! # Joining independent interior motions to the stationary gap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

variable {Ω K D : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B V : Space → Space} {x : Space}

/-- A local solution in a patch strictly containing the moving labels.
There is no condition here involving another cell or the vacuum field. -/
def Cell (D : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (μ p ρ γ : ℝ) (I : Set ℝ) :=
  ∃ Ω K, Ω ⊆ D ∧ Patch Ω K P I ∧ ∀ t ∈ I, Balance Ω B P μ p ρ γ t

theorem Cell.resting (D : Set Space) (B : Space → Space) (μ p ρ γ : ℝ) (I : Set ℝ) :
    Cell D B rest.inner μ p ρ γ I := by
  refine ⟨∅,∅,empty_subset _,⟨isOpen_empty,isCompact_empty,Subset.rfl,contDiff_snd,
    rfl,fun _ _ _ _ => rfl,fun _ _ _ hx => hx.elim⟩,?_⟩
  intro _ _ _ _ _ _
  exact setIntegral_empty

theorem Cell.regular (h : Cell D B P μ p ρ γ I) : Regular P := by
  obtain ⟨_,_,_,a,_⟩ := h
  exact a.regular

theorem Cell.launch (h : Cell D B P μ p ρ γ I) : P 0 = Homeomorph.refl _ := by
  obtain ⟨_,_,_,a,_⟩ := h
  exact a.start

theorem Cell.oriented (h : Cell D B P μ p ρ γ I) (ht : t ∈ I) : Oriented P t D := by
  obtain ⟨_,_,_,a,_⟩ := h
  exact fun x _ => a.positive ht x

theorem Cell.image (h : Cell D B P μ p ρ γ I) (ht : t ∈ I) : P t '' D = D := by
  obtain ⟨_,_,i,a,_⟩ := h
  exact a.image ht (a.sub.trans i)

theorem Cell.work (h : Cell D B P μ p ρ γ I) (ht : t ∈ I)
    (d : UniqueDiffOn ℝ I) (s : Side D B) (v : TestOn D V) :
    (∫ x in P t '' D, spatialWork B P μ p ρ γ t V x) =
      ∫ x in D, first V B (μ*p) x := by
  rw [h.image ht]
  obtain ⟨_,_,i,a,b⟩ := h
  exact a.work_eq ht d i s v (b t ht)

def coupled (P Q : ℝ → Space ≃ₜ Space) : Paths := ⟨P,Q,rest.gap⟩

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
