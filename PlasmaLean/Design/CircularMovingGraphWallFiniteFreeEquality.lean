/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeMoment

/-! # Invariance of the three admissible classes for arbitrary lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- On a moved plasma cell, both the prescribed moments and the entire
admissible physical field class are independent of the lift. -/
structure FreePlasma (D : Set Space) (B : Space → Space) (Φ χ : Space ≃ₜ Space) : Prop where
  region : Φ '' D = χ '' D
  moments : ∀ Y, PlasmaTest (Φ '' D) Y →
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
      (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫)
  admissible : ∀ Y, PlasmaAllowed D Φ B Y ↔ PlasmaAllowed D χ B Y

/-- The vacuum condition tests forms closed throughout a neighbourhood of the closure. -/
structure FreeGap (D : Set Space) (B : Space → Space) (Φ χ : Space ≃ₜ Space) : Prop where
  region : Φ '' D = χ '' D
  moments : ∀ Y, ClosedTest (closure (Φ '' D)) Y →
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
      (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫)
  admissible : ∀ Y, Allowed D Φ B Y ↔ Allowed D χ B Y

/-- Identical deformed volumes, closed-test periods and admissible field classes. -/
structure FreeIndependent (v : TraceVacuum l j A M G F) (H : Space → Space)
    (W : Set Space) (Φ χ : Space ≃ₜ Space) : Prop where
  inner : FreePlasma (core v.R v.z) v.F Φ χ
  middle : FreePlasma (core v.S v.w \ core v.R v.z) v.G Φ χ
  outer : FreeGap (W \ core v.S v.w) (H+v.correction.Y) Φ χ

theorem free_plasma (w : Chart W V Φ) (z : Chart W X χ)
    (s : Side D B) (globalB : GlobalMagnetic Z) (eq : EqOn Z B D)
    (e : Φ '' D = χ '' D)
    (a : ∀ Y, ContDiff ℝ 1 Y → BoundaryNull D (discrepancy Φ χ Y)) :
    FreePlasma D B Φ χ := by
  have same (Y) (t : PlasmaTest (Φ '' D) Y) := equal_moments w z s globalB eq e a t
  refine ⟨e,same,?_⟩
  intro Y
  unfold PlasmaAllowed
  rw [e] at same ⊢
  exact ⟨fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t)⟩,
    fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t).symm⟩⟩

theorem free_gap (w : Chart W V Φ) (z : Chart W X χ)
    (s : Side D B) (globalB : GlobalMagnetic Z) (eq : EqOn Z B D)
    (e : Φ '' D = χ '' D)
    (a : ∀ Y, ContDiff ℝ 1 Y → BoundaryNull D (discrepancy Φ χ Y)) :
    FreeGap D B Φ χ := by
  have same (Y) (t : ClosedTest (closure (Φ '' D)) Y) :
      (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) =
        (∫ x in χ '' D, ⟪pushField χ B x,Y x⟫) := by
    apply equal_moments w z s globalB eq e a
    obtain ⟨T,op,l,c,h⟩ := t
    exact ⟨⟨T,op,l,c⟩,fun x hx => h x (l (subset_closure hx))⟩
  refine ⟨e,same,?_⟩
  intro Y
  unfold Allowed Solves
  rw [e] at same ⊢
  exact ⟨fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t)⟩,
    fun h => ⟨h.1,fun A t => (h.2 A t).trans (same A t).symm⟩⟩

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
