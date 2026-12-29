/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyData

/-! # One material flow for a homologously changing core -/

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

namespace Homology

open Hyperbolic Interior

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

/-- Kinematic data at one instant of a shell flow. -/
structure Slice (φ : Space → ℝ) (k : ℝ) (P : ℝ → Space ≃ₜ Space) (t : ℝ) : Prop where
  regular : Regular P
  positive : ∀ x, 0 < Material.J P t x
  scale : 0 < a k t
  close : ∀ x, |φ (P t x) - φ x| < 1/128
  low : ∀ x, φ x < 7/32 → P t x = x ∧ Material.acceleration P t x = 0
  high : ∀ x, 25/32 < φ x → P t x = a k t • x ∧ Material.acceleration P t x = 0

def joined (φ : Space → ℝ) (k : ℝ) (U : ℝ → Space → Space) (t : ℝ) (x : Space) :=
  if φ x ≤ 1/8 then 0 else if 7/8 ≤ φ x then radial k t x else U t x

/-- Material and Eulerian fields agree on an open band containing
the non-affine motion of the shell. -/
structure Run (φ : Space → ℝ) (k : ℝ) (I : Set ℝ) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (Z : ℝ → Profile MHD.Index) : Prop where
  start : P 0 = Homeomorph.refl _
  launch : Material.velocity P 0 = ramp φ k
  slice : ∀ t ∈ I, Slice φ k P t
  scale : ∀ t ∈ I, 1/2 ≤ a k t
  velocity : ∀ t ∈ I, ∀ x, Material.velocity P t x = joined φ k (MHD.U Z) t (P t x)
  density : ∀ t ∈ I, EqOn (Nonlinear.density (P t)) (MHD.N Z t) (Drift.testing φ)
  magnetic : ∀ t ∈ I, EqOn (pushField (P t) B) (MHD.G Z t) (Drift.testing φ)

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
