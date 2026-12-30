/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSkewPure

/-! # Independent test directions for the intercept and the pure scattering output -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)


open Onset.Skew

variable {σ : ℝ}



theorem skew_identity (f : Space)
    (u : stationary d D e + Onset.Skew.blend σ (pair d D f) = 0) :
    probe D f (affine d σ (1-σ)) + probe D e (intercept d) =
      probe D f (intercept d) := by
  rw [← affine_probe d D f]
  change stationary d D f + Onset.Skew.blend σ (pair d D f) + stationary d D e = stationary d D f
  rw [add_assoc,add_comm _ (stationary d D e),u,add_zero]

theorem skew_projection (f : Space)
    (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (u : stationary dc D e + Onset.Skew.blend σ (pair dc D f) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    ∀ᵐ z ∂volume.restrict D, (∀ᵐ u ∂Species.μ, reaction₀ dc (z,u) = 0) →
      0 = chargeUnit ε * Velocity.response (calibrated x) Y G z e -
        Reciprocal.dragSum x σ (1-σ) (Y.scale z) * ⟪f,Y.current z⟫ := by
  intro Y G
  let A := affine dc σ (1-σ)
  let V := intercept dc
  have q : ∀ᵐ z ∂volume.restrict D,
      probe D f A z + probe D e V z = probe D f V z := by
    have l := Lp.coeFn_add (probe D f A) (probe D e V)
    rw [show probe D f A + probe D e V = probe D f V from skew_identity dc D e f u] at l
    exact l.symm
  filter_upwards [q,probe_ae D f A,probe_ae D e V,probe_ae D f V,
    ae_restrict_of_ae (s:=D) (projection σ (1-σ) r p),
    ae_restrict_of_ae (s:=D) (launch_force r p)] with z i j a b m n h
  rw [j,a,b] at i
  unfold V A at i
  rw [m h f,n h f,n h e] at i
  unfold Y G
  linear_combination -i

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
