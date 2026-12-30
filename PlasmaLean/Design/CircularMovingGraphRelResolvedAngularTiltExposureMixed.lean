/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureDefect

/-! # Two-scale tritium exposure with a sublinear background -/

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


namespace Mixed

/-- A fast tritium rate, bounded deuterium and electron rates, and an
independent envelope on all rates away from tritium. In limits the
envelope need only be sublinear in the tritium rate. -/
structure Band (R : ℝ) (Q : ℝ → ℝ) (y : ℝ) (α : Fin 6 → ℝ) : Prop where
  pos : ∀ i, 0 ≤ α i
  tritium : α 1 = y
  left : α 0 ≤ R
  right : α 2 ≤ R
  bound : ∀ i, i ≠ 1 → α i ≤ Q y

def clock (α : Fin 6 → ℝ) (i : Fin 6) (r : ℝ) := α i/r^3

def moving (_d : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ) :=
  angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (clock α)

def speedAt (_d : BalancedPulse b W S w Λ L F hi rate) (α : Fin 6 → ℝ) :=
  speed x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (clock α)

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
