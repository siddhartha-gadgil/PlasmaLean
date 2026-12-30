/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticMask

/-! # A single smooth test for contact of a thermal history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain


open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ : ℝ} {F : Space → Space}
    {h : Space → ℝ} {s : Gross.Tree.Kinetic.State}

variable (m : Mask k) (ℓ : ℝ) (i : Fin 4)

def height (x : Space) := m.η (ℓ⁻¹ • x) * k.h (ℓ⁻¹ • x)

def correction (x : Space) :=
  (Collar.coupling i * ℓ)⁻¹ • m.localize (corrector B k.g) (ℓ⁻¹ • x)

def guard (x : Space) := (k.δ * (1 - m.η (ℓ⁻¹ • x))) ^ 2

def variableJet (y : SI.System W) :=
  scalar i (height m ℓ) + moment y i (correction m ℓ i)

def detector (y : SI.System W) :=
  Jet.product (frequency y i) (variableJet m ℓ i y) (variableJet m ℓ i y) +
    scalar i (guard m ℓ)

theorem variable_mem (y : SI.System W) (c : Smooth k) :
    variableJet m ℓ i y ∈ tests y i := by
  have d : ContDiff ℝ ∞ (fun x : Space => ℓ⁻¹ • x) := contDiff_id.const_smul _
  exact (tests y i).add_mem
    (scalar_mem y i ((m.regular c.level).comp d))
    (moment_mem y i (((m.regular c.correction).comp d).const_smul _))

theorem detector_mem (y : SI.System W) (c : Smooth k) :
    detector m ℓ i y ∈ tests y i := by
  have a := variable_mem m ℓ i y c
  refine (tests y i).add_mem ((Kinetic.closed y i).mul _ a _ a) (scalar_mem y i ?_)
  have h := m.smooth
  unfold guard
  fun_prop

theorem detector_value (y : SI.System W) (s : Phase) :
    (detector m ℓ i y).1 s =
      (height m ℓ s.2.1 + ⟪s.2.2,correction m ℓ i s.2.1⟫)^2 + guard m ℓ s.2.1 := by
  rw [pow_two]
  rfl

theorem detector_nonneg (y : SI.System W) (s : Phase) : 0 ≤ (detector m ℓ i y).1 s := by
  rw [detector_value,guard]
  positivity

end Magnetic

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
