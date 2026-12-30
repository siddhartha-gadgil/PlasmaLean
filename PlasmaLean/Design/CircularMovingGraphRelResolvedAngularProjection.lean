/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlope

/-! # Exact electric projection of the linear current response near vacuum -/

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



theorem projection (σD σE : ℝ) (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    let A := affine dc (σD) (σE)
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, reaction₀ dc (y,u) = 0) →
      ∀ e : Space, ⟪e,readE (A y)⟫ = chargeUnit ε * Velocity.response (calibrated x) Y G y e -
        Reciprocal.dragSum x (σD) (σE) (Y.scale y) * ⟪e,Y.current y⟫ := by
  intro Y G A
  let D := scatter dc.profile.data 0
  let E := scatter dc.profile.data 2
  obtain ⟨z,m⟩ := exists_current dc
  have q := (current_active dc.profile.data z m).1
  filter_upwards [launch_force r p,scatter_ae dc.profile.data 0,scatter_ae dc.profile.data 2,
    Lp.coeFn_add (σD • D + σE • E) (intercept dc),
    Lp.coeFn_add (σD • D) (σE • E), Lp.coeFn_smul (σD) D,Lp.coeFn_smul (σE) E]
    with y u i j k n t s l e
  obtain ⟨v,w⟩ := exact_coefficients dc.profile.data q y
  change ⟪e,readE ((σD • D + σE • E + intercept dc) y)⟫ = _
  change D y = _ at i
  change E y = _ at j

  rw [k,Pi.add_apply,n,Pi.add_apply,t,s,Pi.smul_apply,Pi.smul_apply,i,j,v,w]
  simp only [map_add,map_smul,map_neg,read_source,inner_add_right,real_inner_smul_right,
    inner_neg_right,u l e,Reciprocal.dragSum,Y,G]
  ring

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
