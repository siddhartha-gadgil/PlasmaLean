/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAffine

/-! # The finite-device quadratic polynomial in the two active rate parameters -/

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



variable {W' : Set Space} {L' : ℝ} {rate' : Fin 6 → ℝ → ℝ}
    (d : BalancedPulse b W S w Λ L F hi rate)
    (d' : BalancedPulse b W' S w Λ L' F hi rate')




def energyPolynomial (V A B : MaxwellGroup.State) (s t : ℝ) :=
    ‖V‖^2 + 2*s*⟪A,V⟫ + 2*t*⟪B,V⟫ +
      s^2*‖A‖^2 + 2*s*t*⟪A,B⟫ + t^2*‖B‖^2

theorem expansion (V A B : MaxwellGroup.State) (s t : ℝ) :
    ‖s • A + t • B + V‖^2 = energyPolynomial V A B s t := by
  simp only [energyPolynomial,norm_add_sq_real,inner_add_left,real_inner_smul_left,
    real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem polynomial_quartic (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let E := energyPolynomial (intercept d') (scatter d'.profile.data 0)
      (scatter d'.profile.data 2)
    Tendsto (fun t : ℝ => electricJoules dc t / t^4) (𝓝[>] 0)
      (𝓝 (pressureUnit * SI.light^3 * E (α 0) (α 2) / 8)) := by
  simpa only [affine,expansion] using affine_quartic d' r p

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
