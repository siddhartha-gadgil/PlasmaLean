/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureKernel
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapUniform

/-! # Tests for the scaled inhomogeneous angular equation -/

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
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


/-- Uniformly compact in position and on a momentum annulus. There is no
time cutoff here, allowing exact inversion of the scalar forced equation. -/
structure Profile (F : ℝ → Species.Phase → ℝ) : Prop where
  smooth : ∀ i : Fin 6, ContDiff ℝ ∞ (fun z : ℝ × Space × Space =>
    F z.1 (z.2.1, i, z.2.2))
  support : ∃ R > (0:ℝ), ∃ r > (0:ℝ), ∀ t z, F t z ≠ 0 →
    ‖z.1‖ ≤ R ∧ ‖z.2.2‖ ∈ Icc r R

structure Trial (F : ℝ → Species.Phase → ℝ) : Prop extends Profile F where
  init : ∀ z, F 0 z = 0

def lap (F : Species.Phase → ℝ) (z : Species.Phase) :=
  (primary 1 z.2.1 / ‖z.2.2‖^3) *
    Bath.AngleTest.lap (fun p => F (z.1,z.2.1,p)) z.2.2

def forced (F : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  deriv (fun t => F t z) s - lap (F s) z

def trialSource (F : ℝ → Species.Phase → ℝ) (s : ℝ) := pack (forced F s)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
