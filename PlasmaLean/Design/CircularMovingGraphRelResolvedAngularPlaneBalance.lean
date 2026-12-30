/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneRow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularProjection
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTestWeights
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumGateNumber

/-! # The magnetic term and both collision rates reduce to one solenoidal correction -/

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


variable {η κ : ℝ} {h g : ℝ → ℝ}



theorem scalar_balance {q z u a t H G c j : ℝ}
    (p : q ≠ 0) (b : 0 = q * (z*u - a) - t*j)
    (k : H*t = c) (m : G = H*z) :
    G*u - H*a = (c/q)*j := by
  subst G c
  field_simp
  linear_combination -H*b

/-- The assumption of no projected electric response is only needed at
small positive fractions. No pointwise evaluation of a singular weight
at the vacuum is required. -/
theorem plane_balance (σD σE : ℝ) (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (k : ∀ t ∈ Ioc (0:ℝ) η,
      h t * Reciprocal.dragSum x (σD) (σE) (cold t) = κ ∧
      g t = h t * Velocity.ZB (calibrated x) (cold t))
    (e : Space)
    (o : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ∀ᵐ u ∂Species.μ, reaction₀ dc (z,u) = 0)
    (a : ∀ᵐ z, fraction w (expand Λ (outsideRegion v)) z ∈ Ioc (0:ℝ) η →
      ⟪e,readE (affine dc (σD) (σE) z)⟫ = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let P := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let Q := Velocity.stress (calibrated x) Y e
    let j := fun z => (κ/chargeUnit ε) • Y.current z
    let θ := fraction w (expand Λ (outsideRegion v))
    ∀ᵐ z, θ z ∈ Ioc 0 η →
      g (θ z) * fieldDiv P z - h (θ z) * fieldDiv Q z = ⟪e,j z⟫ := by
  intro Y P Q j θ
  obtain ⟨y,u⟩ := exists_current dc
  have q := (current_active dc.profile.data y u).1
  filter_upwards [projection σD σE r p,o,a] with z i l t m
  have f := i (l m) e
  rw [t m,Velocity.response,← pressure_equation (d:=dc) m.1] at f
  unfold j
  rw [real_inner_smul_right]
  exact scalar_balance q f (k _ m).1 (k _ m).2

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
