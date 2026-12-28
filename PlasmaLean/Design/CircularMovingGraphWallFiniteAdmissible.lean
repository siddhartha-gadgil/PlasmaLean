/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCoercive
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvection

/-! # Admissible material data and attainment of the reference energy -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

theorem preserved_zero (D : Set Space) : Preserved D 0 :=
  ⟨MemLp.zero,fun _ _ _ => by simp⟩

namespace Trial

/-- The original mass and flux in all three regions. -/
def reference (u : WallData v H μ p q b i o U J D W Ψ C) (γ : ℝ) : Trial v W γ where
  X := 0
  Y := 0
  Z := 0
  n := fun _ => 1
  m := fun _ => 1
  inner := preserved_zero _
  middle := preserved_zero _
  outer := (preserved_zero _).null
  coreMass := unit_mass (inner_side v) γ
  shellMass := unit_mass (middle_side u) γ

include u in
theorem attained (γ : ℝ) :
    (reference u γ).changeEnergy H 0 μ p q = 0 := by
  have d : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
  simp [changeEnergy,reference,excess,stored,pathJac,initial,d]

/-- Any two independent material rearrangements in the reference
plasma cells and any vacuum flux increment satisfying the fixed periods. -/
def advected (u : WallData v H μ p q b i o U J D W Ψ C)
    {T S : Space ≃ₜ Space}
    (a : MaterialPath (core v.R v.z) T)
    (b : MaterialPath (core v.S v.w \ core v.R v.z) S)
    (z : NullFlux (W \ core v.S v.w) Z) (γ : ℝ) : Trial v W γ where
  X := pushField T v.F - v.F
  Y := pushField S v.G - v.G
  Z := Z
  n := density T
  m := density S
  inner := (a.inner v γ).1
  middle := (b.middle u γ).1
  outer := z
  coreMass := (a.inner v γ).2
  shellMass := (b.middle u γ).2

end Trial

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
