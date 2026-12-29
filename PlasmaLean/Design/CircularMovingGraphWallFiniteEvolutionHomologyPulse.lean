/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyCost
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorHomologyJetClosure

/-! # Simultaneous magnetic, mechanical and regularity conclusions -/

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

open Stress Hyperbolic

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} {φ : Space → ℝ}
    {P : ℝ → Space ≃ₜ Space}

/-- An ideal pulse on the original device. The inner surface is
uniformly dilated at rate k, with either sign allowed. -/
structure Pulse (ρ σ T ε η k : ℝ) (P : ℝ → Space ≃ₜ Space) : Prop where
  active : k ≠ 0
  solution : Solution w.v w.H w.W pulsePermeability 512696.52288 461426.870592
    ρ σ (4/3) (paths P) (Icc 0 T)
  open_regular : OpenRegular (core w.v.R w.v.z) (core w.v.S w.v.w) w.v.F w.v.G P (Icc 0 T)
  boundary : ClosedRegular (core w.v.R w.v.z) (core w.v.S w.v.w) w.v.F w.v.G P (Icc 0 T)
  energy : 0 < cost w ρ k ∧ ∀ t ∈ Icc 0 T,
    Evolution.motionEnergy w.v pulsePermeability ρ σ (paths P) t ∈ Ico (cost w ρ k) ε
  magnetic : ∀ t ∈ Icc 0 T, Marked w P k t
  dilation : ∀ t ∈ Icc 0 T, ∀ x ∈ closure (core w.v.R w.v.z),
    P t x = a k t • x ∧ density (P t) (P t x) = (a k t)⁻¹^3 ∧
      pushField (P t) w.v.F (P t x) = (a k t)⁻¹^2 • w.v.F x
  scale : ∀ t ∈ Icc 0 T, 1/2 ≤ a k t
  outside : ∀ t ∈ Icc 0 T, EqOn (P t) id (core w.v.S w.v.w)ᶜ
  volume_eq : ∀ t ∈ Icc 0 T,
    volume.real (P t '' core w.v.R w.v.z) = a k t ^ 3 * volume.real (core w.v.R w.v.z)
  distinct : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, t ≠ s →
    volume.real (P t '' core w.v.R w.v.z) ≠ volume.real (P s '' core w.v.R w.v.z)
  material : RestBound (core w.v.R w.v.z) (core w.v.S w.v.w) w.v.F w.v.G P (Icc 0 T) η
  interior : JetControl (core w.v.R w.v.z) w.v.G P (Icc 0 T) η
  first : JetError 1 (closure (core w.v.R w.v.z)) w.v.F P (Icc 0 T) η
  second : JetError 1 (closure (core w.v.S w.v.w \ closure (core w.v.R w.v.z)))
    w.v.G P (Icc 0 T) η

end Homology
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
