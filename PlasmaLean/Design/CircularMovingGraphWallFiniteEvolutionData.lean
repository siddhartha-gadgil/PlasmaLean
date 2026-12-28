/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteGapStatic

/-! # Moving cells, continuity of normal velocity and weak momentum balance -/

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

/-- The two independent material motions and a moving chart for the
vacuum. There is no material mass assigned to the third map. -/
structure Paths where
  inner : ℝ → Space ≃ₜ Space
  shell : ℝ → Space ≃ₜ Space
  gap : ℝ → Space ≃ₜ Space

def displacement (R : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) := R t x - x

/-- Normal traces agree. Tangential slip is unconstrained. -/
def Joined (E : Plane → Space) (Φ : Space ≃ₜ Space) (X Z : Space → Space) :=
  ∀ a : Plane, ∃ d : Plane, fderiv ℝ (Φ ∘ E) a d = X (Φ (E a)) - Z (Φ (E a))

def TestOn (D : Set Space) (X : Space → Space) :=
  ∀ x ∈ closure D, ContDiffAt ℝ 1 X x

/-- Tests in the current regions. The vacuum test vanishes at the
fixed wall and the two interfaces each have a common normal rate. -/
structure Test (v : TraceVacuum l j A M G F) (W : Set Space) (m : Paths) (t : ℝ)
    (X Z L : Space → Space) : Prop where
  inner : TestOn (m.inner t '' core v.R v.z) X
  shell : TestOn (m.shell t '' (core v.S v.w \ core v.R v.z)) Z
  gap : TestOn (m.gap t '' (W \ core v.S v.w)) L
  firstTrace : Joined (torusMap v.R v.z) (m.gap t) X Z
  lastTrace : Joined (torusMap v.S v.w) (m.gap t) Z L
  wall : EqOn L 0 Wᶜ

def Regular (R : ℝ → Space ≃ₜ Space) :=
  ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2)

def Oriented (R : ℝ → Space ≃ₜ Space) (t : ℝ) (D : Set Space) :=
  ∀ x ∈ closure D, 0 < Material.J R t x

structure MotionOn (v : TraceVacuum l j A M G F) (W : Set Space) (m : Paths)
    (I : Set ℝ) : Prop where
  inner : Regular m.inner
  shell : Regular m.shell
  gap : Regular m.gap
  corePos : ∀ t ∈ I, Oriented m.inner t (core v.R v.z)
  shellPos : ∀ t ∈ I, Oriented m.shell t (core v.S v.w \ core v.R v.z)
  chart : ∀ t ∈ I, Chart W (displacement m.gap t) (m.gap t)
  coreImage : ∀ t ∈ I, m.inner t '' core v.R v.z = m.gap t '' core v.R v.z
  shellImage : ∀ t ∈ I, m.shell t '' (core v.S v.w \ core v.R v.z) =
    m.gap t '' (core v.S v.w \ core v.R v.z)

/-- The weak momentum equation for all admissible virtual velocities
in the three current regions, in magnetic units. -/
def Momentum (v : TraceVacuum l j A M G F) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) (Y : Space → Space) :=
  ∀ X Z L, Test v W m t X Z L →
    (∫ y in m.inner t '' core v.R v.z, spatialWork v.F m.inner μ p ρ γ t X y) +
    (∫ y in m.shell t '' (core v.S v.w \ core v.R v.z), spatialWork v.G m.shell μ q σ γ t Z y) +
    (∫ y in m.gap t '' (W \ core v.S v.w), first L Y 0 y) = 0

/-- Neither energy conservation nor a minimizing inequality is an input. -/
def Equations (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q ρ σ γ : ℝ) (m : Paths) (t : ℝ) :=
  ∃ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y ∧
    Momentum v W μ p q ρ σ γ m t Y

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
