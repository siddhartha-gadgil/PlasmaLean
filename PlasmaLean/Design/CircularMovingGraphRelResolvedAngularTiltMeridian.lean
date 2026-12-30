/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltData

/-! # The scalar tilted heat equation and approximation interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

/-- The angular heat generator on the transverse sector after removing
the linear factor, differentiated `k` times along the meridian. -/
def meridian (k : ℕ) (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1-z^2) * deriv (deriv g) z - (4+2*(k:ℝ))*z*deriv g z -
    ((k:ℝ)+1)*((k:ℝ)+2)*g z

/-- Weighted response at velocity magnitude `v`, collision time `t` and
negative direction cosine `z`. -/
abbrev Response := ℝ → ℝ → ℝ → ℝ

structure Approximation (r R M N ε : ℝ) (f : Response) : Prop where
  smooth : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => f x.1 x.2.1 x.2.2)
  start : ∀ v ∈ Icc (0:ℝ) R, ∀ z ∈ Icc (-1:ℝ) 1,
    |(1-v*z) * f v 0 z - meridian 0 (fun u => (1-v*u)⁻¹) z| ≤ ε
  shift : ∀ v ∈ Icc (0:ℝ) R, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
    |(1-v*z) * deriv (fun s => f v s z) t - meridian 0 (f v t) z| ≤ ε
  decay : ∀ v ∈ Icc (0:ℝ) R, ∀ t ≥ (0:ℝ), ∀ z ∈ Icc (-1:ℝ) 1,
    let D := (if v ≤ r then M else N) * Real.exp (-t)
    |f v t z| ≤ D ∧ |deriv (fun u => f u t z) v| ≤ D ∧
      |deriv (fun s => f v s z) t| ≤ D ∧ |deriv (f v t) z| ≤ D

def Approximable : Prop :=
  ∀ r ∈ Ico (0:ℝ) 1, ∃ M ≥ (0:ℝ),
    ∀ R ∈ Ico (0:ℝ) 1, ∃ N ≥ (0:ℝ),
    ∀ ε > (0:ℝ), ∃ f, Approximation r R M N ε f

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
