/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitThermal

/-! # A collar supporting a magnetic guiding correction -/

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


/-- At reference positions, with the magnetic field in tesla. -/
def corrector (B g : Space → Space) (x : Space) : Space :=
  (‖B x‖ ^ 2)⁻¹ • cross (B x) (g x)

/-- Data on a reference collar. Only the defining function needs to
extend continuously to the edge. The level zero can have either
orientation. The orbit argument needs no sign convention. -/
structure Collar (B : Space → Space) where
  Ω : Set Space
  h : Space → ℝ
  g : Space → Space
  δ : ℝ
  A : ℝ
  C : ℝ
  G : ℝ
  positive : 0 < δ
  nonnegA : 0 ≤ A
  nonnegC : 0 ≤ C
  nonnegG : 0 ≤ G
  domain : IsOpen Ω
  continuous : ContinuousOn h (closure Ω)
  edge : ∀ x ∈ frontier Ω, δ ≤ |h x|
  field : ContinuousOn B Ω
  nonzero : ∀ x ∈ Ω, B x ≠ 0
  radial : ∀ x ∈ Ω, HasFDerivAt h (innerSL ℝ (g x)) x
  smooth : ∀ x ∈ Ω, DifferentiableAt ℝ (corrector B g) x
  size : ∀ x ∈ Ω, ‖corrector B g x‖ ≤ A
  slope : ∀ x ∈ Ω, ‖fderiv ℝ (corrector B g) x‖ ≤ C
  tangent : ∀ x ∈ Ω, |⟪B x,g x⟫| ≤ G * ‖B x‖ * |h x|

namespace Collar

variable {B : Space → Space} (k : Collar B)

/-- A measured momentum uses keV/c. Accordingly, the coefficient of
the Lorentz force is c q / j, with q in coulombs and j in J/keV. -/
def coupling (i : Fin 4) : ℝ := SI.light / Fusion.keV * SI.charge i

/-- Maximum possible initial distance in the defining coordinate for
a history that can reach level zero within time T. -/
def width (ℓ Q P V T : ℝ) :=
  P / (|Q| * ℓ) * (2*k.A + k.C*(V*T/ℓ)) * Real.exp (k.G*(V*T/ℓ))

end Collar

end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
