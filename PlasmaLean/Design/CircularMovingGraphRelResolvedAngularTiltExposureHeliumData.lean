/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumLow

/-! # The signed dipole of the launched helium birth spectrum -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}

/-- Current of a newborn helium distribution in direction `j`, resolved
by a bounded weight in laboratory kinetic energy. -/
def reading (G : Space → ℝ) (j : Space) (f : ℝ → ℝ) :=
  ∫ p : Space, G p * f (kinetic p) * ⟪Average.V Collision.A p,j⟫

/-- This sector is separated from the remainder of the spectrum by
a strict nonzero margin in the angular relaxation rate. -/
structure Sign (G : Space → ℝ) (j : Space) : Prop where
  strict : reading G j ((Iio 1950).indicator (fun _ => 1)) < 0
  low : ∀ f : ℝ → ℝ, Measurable f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
    (∀ x, 0 ≤ f x) → (∀ x, 2000 ≤ x → f x = 0) → reading G j f ≤ 0

/-- Geometric conditions on a cell of the smooth launch where the
activated reaction occurs in the presence of electric current. -/
structure Live (d : BalancedPulse b W S w Λ L F hi rate) (r : Measurement d)
    (z : Space) : Prop where
  scale : (J.state w Λ (S (w/Λ))).scale z ∈ Ioc (0.99:ℝ) 1
  current : (J.state w Λ (S (w/Λ))).current z ≠ 0
  number : let Y := J.state w Λ (S (w/Λ))
           0 < (calibrated x).number (Y.scale z) (Y.pressure z) (Y.stress z)
  gate : 0 < rawGate v.a.p (r.cells 0 z)

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
