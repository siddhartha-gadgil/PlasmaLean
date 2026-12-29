/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleVacuum

/-! # Ideal equations on the enlarged regions with physical surface tests -/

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

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

/-- Tests in the current regions. The vacuum test vanishes at the
fixed wall and the two interfaces each have a common normal rate. -/
structure Test (Λ : ℝ) (v : TraceVacuum l j A M G F) (W : Set Space) (m : Paths) (t : ℝ)
    (X Z L : Space → Space) : Prop where
  inner : TestOn (m.inner t '' (Dilation.back Λ ⁻¹' core v.R v.z)) X
  shell : TestOn (m.shell t '' (Dilation.back Λ ⁻¹' (core v.S v.w \ core v.R v.z))) Z
  gap : TestOn (m.gap t '' (Dilation.back Λ ⁻¹' (W \ core v.S v.w))) L
  firstTrace : Joined (torusMap (Λ • v.R) (Λ • v.z)) (m.gap t) X Z
  lastTrace : Joined (torusMap (Λ • v.S) (Λ • v.w)) (m.gap t) Z L
  wall : EqOn L 0 (Dilation.back Λ ⁻¹' W)ᶜ

structure MotionOn (Λ : ℝ) (v : TraceVacuum l j A M G F) (W : Set Space) (m : Paths)
    (I : Set ℝ) : Prop where
  inner : Regular m.inner
  shell : Regular m.shell
  gap : Regular m.gap
  corePos : ∀ t ∈ I, Oriented m.inner t (Dilation.back Λ ⁻¹' core v.R v.z)
  shellPos : ∀ t ∈ I, Oriented m.shell t (Dilation.back Λ ⁻¹' (core v.S v.w \ core v.R v.z))
  chart : ∀ t ∈ I, Chart (Dilation.back Λ ⁻¹' W) (displacement m.gap t) (m.gap t)
  coreImage : ∀ t ∈ I, m.inner t '' (Dilation.back Λ ⁻¹' core v.R v.z) =
    m.gap t '' (Dilation.back Λ ⁻¹' core v.R v.z)
  shellImage : ∀ t ∈ I, m.shell t '' (Dilation.back Λ ⁻¹' (core v.S v.w \ core v.R v.z)) =
    m.gap t '' (Dilation.back Λ ⁻¹' (core v.S v.w \ core v.R v.z))

/-- The weak momentum equation for all admissible virtual velocities
in the three current regions, in magnetic units. -/
def Momentum (Λ : ℝ) (v : TraceVacuum l j A M G F) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) (Y : Space → Space) :=
  ∀ X Z L, Test Λ v W m t X Z L →
    (∫ y in m.inner t '' (Dilation.back Λ ⁻¹' core v.R v.z),
      spatialWork (v.F ∘ Dilation.back Λ) m.inner μ p ρ γ t X y) +
    (∫ y in m.shell t '' (Dilation.back Λ ⁻¹' (core v.S v.w \ core v.R v.z)),
      spatialWork (v.G ∘ Dilation.back Λ) m.shell μ q σ γ t Z y) +
    (∫ y in m.gap t '' (Dilation.back Λ ⁻¹' (W \ core v.S v.w)), first L Y 0 y) = 0

/-- Neither energy conservation nor a minimizing inequality is an input. -/
def Equations (Λ : ℝ) (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) :=
  ∃ Y, Gap.Static (Dilation.back Λ ⁻¹' (W \ core v.S v.w)) ((H+v.correction.Y) ∘ Dilation.back Λ)
      (m.gap t) Y ∧
    Momentum Λ v W μ p q ρ σ γ m t Y

/-- A smooth ideal solution with prescribed initial positions. The
initial velocities are free up to the equations and the geometry. -/
structure Solution (Λ : ℝ) (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (I : Set ℝ) : Prop where
  motion : MotionOn Λ v W m I
  launch : Launch m
  innerMass : 0 < ρ
  shellMass : 0 < σ
  adiabatic : 1 < γ
  equations : ∀ t ∈ I, Equations Λ v H W μ p q ρ σ γ m t

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
