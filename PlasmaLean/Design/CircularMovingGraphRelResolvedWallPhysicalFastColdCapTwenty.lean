/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdCapPrice

/-! # A conditional two-millimetre launch at twenty metres per reference unit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual
open Forms
namespace Cap
variable {O : Set Space} {d n₀ : ℝ} {z₀ y₀ p n : Space} {h q₀ B t ξ : ℝ} {b : Surface O} {f : Space → ℝ} {V : Space → Space}

open Contract Burn Cuts Mild.Pulse.Spatial

/-- Sufficient geometric and surface-current bounds for the 2 mm
price at 20 metres per reference unit. They are conditions on the actual
device. They do not include a field or a sheet mollification estimate. -/
structure TwoMM (u : Traces v) : Prop where
  sep : Separate v 0.0001
  first : Secants (inside v) u.f 700
  last : Secants (outsideRegion v) u.g 10
  small : ∀ y ∈ frontier (inside v), ‖u.weight y‖ ≤ 4.93
  outer : ∀ y ∈ frontier (outsideRegion v), ‖u.weight y‖ ≤ 0.366

theorem TwoMM.conditions (a : TwoMM u) : Conditions u 0.0001 0.223 := by
  refine ⟨by norm_num,by norm_num,a.sep,⟨0.99,by norm_num,a.first.coherent u.first
    (by norm_num),?_⟩,⟨10,a.last,by norm_num⟩,?_⟩
  · intro y h
    linarith only [a.small y h]
  intro y h
  linarith only [a.outer y h]

/-- Nonnegativity needs the stress only at the stated ratio. -/
theorem TwoMM.sign (a : TwoMM u) (s : v.a.Sharp) (x : Zone v.a c 1)
    (t : Correction J 0.0001 M S) (k : M ≤ 78.125) :
    ∀ p, 0 ≤ launch x (chargeUnit Gyro.epsVac)
      (J.state (0.002/SI.light) (20/SI.light) S) p :=
  (a.conditions.current J).two_mm s x t k

/-- Actual loading uses the phase and stress caps of the fixed family.
Its certified interval must include the indicated relative width. -/
theorem TwoMM.loaded (a : TwoMM u) (s : v.a.Sharp)
    {b : Family J x (chargeUnit Gyro.epsVac) M 10} {δ : ℝ}
    (f : Fixed b W D δ) (d : 0.0001 ≤ δ) (k : M ≤ 78.125) :
    Nonempty (Loaded b W D (0.002/SI.light) (20/SI.light)) :=
  f.two_mm s d k (a.conditions.current J)

end Cap

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
