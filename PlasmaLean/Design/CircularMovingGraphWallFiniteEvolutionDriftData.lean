/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDynamics

/-! # A translating core and a transition layer in the shell -/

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

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

namespace Drift


/-- All three charts are the same. The motion can be nontrivial
inside the outer plasma surface, while the vacuum stays fixed. -/
def paths (P : ℝ → Space ≃ₜ Space) := Paths.mk P P P

def band (φ : Space → ℝ) (a b : ℝ) := {x | φ x ∈ Ioo a b}

/-- A smooth coordinate separating the two plasma surfaces. -/
structure Cut (φ : Space → ℝ) (D E : Set Space) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  core : EqOn φ 1 (closure D)
  shell : tsupport φ ⊆ E

/-- A Cauchy solution only on the transition layer. The high edge
coincides with a rigid translation and the low edge is at rest. -/
structure Layer (φ : Space → ℝ) (c : Space) (I : Set ℝ) (B : Space → Space)
    (μ p ρ γ : ℝ) (N : ℝ → Space → ℝ) (U G : ℝ → Space → Space) : Prop where
  laws : Interior.System (band φ (1/8) (7/8)) I B μ p ρ γ N U G
  smooth : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (7/8),
    ContDiffAt ℝ 2 (Function.uncurry U) (t,x)
  low : ∀ t ∈ I, ∀ x ∈ band φ (1/8) (1/4), U t x = 0
  high : ∀ t ∈ I, ∀ x ∈ band φ (3/4) (7/8), U t x = c

/-- Only the middle of the shell can contribute a nontrivial
deformation gradient or acceleration. -/
structure Slice (φ : Space → ℝ) (c : Space) (P : ℝ → Space ≃ₜ Space) (t : ℝ) : Prop where
  regular : Regular P
  positive : ∀ x, 0 < Material.J P t x
  close : ∀ x, |φ (P t x) - φ x| < 1/128
  low : ∀ x, φ x < 7/32 → P t x = x ∧ Material.acceleration P t x = 0
  high : ∀ x, 25/32 < φ x → P t x = x + t • c ∧ Material.acceleration P t x = 0

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
