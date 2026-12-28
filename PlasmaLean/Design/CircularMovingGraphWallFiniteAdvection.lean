/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvectionTangent

/-! # Independent material isotopies of the core and annular plasma cells -/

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


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B G F : Map3}
    {v : TraceVacuum l j A B G F} {H : Space → Space} {μ p q b : ℝ}
    {i o : CurvedFace} {U V D W : Set Space} {Ψ : Space ≃ₜ Space} {C : ℝ}

namespace MaterialPath

variable {T S : Space ≃ₜ Space}

/-- The core material can slip tangentially by any isotopy preserving the
core. Its advected field and density obey the fixed-cell constraints. -/
theorem inner (v : TraceVacuum l j A B G F) (m : MaterialPath (core v.R v.z) T) (γ : ℝ) :
    Preserved (core v.R v.z) (pushField T v.F - v.F) ∧
      Mass (core v.R v.z) γ (density T) := by
  exact ⟨m.preserved (inner_side v) (inner_noThrough v),
    m.mass (inner_side v) γ⟩

/-- On the annular cell we retain the two independent boundary components
and test against every closed one-form, including those with periods. -/
theorem middle (m : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (u : WallData v H μ p q b i o U V D W Ψ C) (γ : ℝ) :
    Preserved (core v.S v.w \ core v.R v.z) (pushField S v.G - v.G) ∧
      Mass (core v.S v.w \ core v.R v.z) γ (density S) := by
  exact ⟨m.preserved (middle_side u) (middle_noThrough u),
    m.mass (middle_side u) γ⟩

/-- Different endpoint maps are allowed on the two sides of the pressure
jump. In particular their restrictions to the common interface can differ. -/
theorem cells (m : MaterialPath (core v.R v.z) T)
    (n : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (u : WallData v H μ p q b i o U V D W Ψ C) (γ : ℝ) :
    (Preserved (core v.R v.z) (pushField T v.F - v.F) ∧
      Mass (core v.R v.z) γ (density T)) ∧
    (Preserved (core v.S v.w \ core v.R v.z) (pushField S v.G - v.G) ∧
      Mass (core v.S v.w \ core v.R v.z) γ (density S)) :=
  ⟨m.inner v γ,n.middle u γ⟩

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
