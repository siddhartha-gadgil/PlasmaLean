/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressGaugeFaces

/-! # Classical representatives of a finite-energy displacement -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (e : Strain u s) (k : Audit.Labels u s) {x : s.V} {w : Dilation.KineticSpace v}

/-- Continuous representatives of the L² variation fields and continuous values
of the two Green normal traces. This is a spatial assumption at one time. -/
structure Spatial (x : s.V) where
  core : Gauge (e.B₁ x) (e.d₁ x)
  shell : Gauge (e.B₂ x) (e.d₂ x)
  gap : Regular (e.B₃ x) 0
  inner : Label
  outer : Label
  f : OnFace i inner
  g : OnFace o outer
  read₁ : (k.f x : Plane → ℝ) =ᵐ[cellMeasure] inner
  read₂ : (k.g x : Plane → ℝ) =ᵐ[cellMeasure] outer

variable {u s e k}

/-- Actual jump of linearized total pressure at each moving face. -/
def Spatial.first (A : Spatial u s e k x) :=
  mismatch Ψ i v.F v.G μ
    (A.core.trace Ψ i v.F μ (γ*p)) (A.shell.trace Ψ i v.G μ (γ*q)) A.inner

def Spatial.last (A : Spatial u s e k x) :=
  mismatch Ψ o v.G (H+v.correction.Y) μ
    (A.shell.trace Ψ o v.G μ (γ*q)) (traceP Ψ o (H+v.correction.Y) A.gap μ 0) A.outer

def Spatial.bulk (A : Spatial u s e k x) (w : Dilation.KineticSpace v) :=
  A.core.momentum v.F (coreField v ρ w) μ (γ*p) ρ ∧
  A.shell.momentum v.G (shellField v σ w) μ (γ*q) σ

/-- Both momentum equations in the physical L² spaces and pointwise
pressure balance at both interfaces. -/
def Spatial.equations (A : Spatial u s e k x) (w : Dilation.KineticSpace v) :=
  A.bulk w ∧ (∀ z, A.first z = 0) ∧ (∀ z, A.last z = 0)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
