/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailRadius

/-! # Magnetic streaming commutes with tritium angular damping at launch -/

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

variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem along_drift (s : ℝ) (z : Species.Phase) (e : ℝ) (H : Space → Space) :
    HasDerivAt (fun r : ℝ =>
      Real.exp (-(6/‖(line z (Angular.drift e 0 H z) r).2.2‖^3)*s)) 0 0 := by
  by_cases j : z.2.2 = 0
  · have a : (Angular.drift e 0 H z).2 = 0 := by
      simp [Angular.drift,j,Average.V,Fields.cross]
    simp only [line,a,j,smul_zero,zero_add]
    exact hasDerivAt_const _ _
  exact factor_derivative j (orthogonal z e H) s

theorem transport_eq (h : 0 ≤ s) (z : Species.Phase) :
    transport d (orbit d s) z =
      transport d (resting d) z + Real.exp (-(6/‖z.2.2‖^3)*s) *
        (transport d (orbit d 0) z - transport d (resting d) z) := by
  let D := Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z
  have i := line_derivative z D (resting_test d)
  have y := line_derivative z D (orbit_test d le_rfl)
  have a := along_drift s z (chargeUnit ε) (LaunchStress.magnetic v w Λ)
  have l := i.add (a.mul (y.sub i))
  have k := line_derivative z D (orbit_test d h)
  simp only [Pi.add_def,Pi.mul_def,Pi.sub_def,zero_mul,zero_add] at l
  rw [show (fun r : ℝ => orbit d s (line z D r)) = _
    from funext fun r => orbit_eq d s (line z D r)] at k
  rw [show line z (Angular.drift (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) z) 0 = z by
    simp [line] ] at l
  exact k.unique l

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
