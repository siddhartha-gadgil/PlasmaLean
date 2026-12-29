/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularForce

/-! # The velocity-stress force response is exact transverse to the current -/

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


theorem current_transverse (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    let A := affine dc (α 0) (α 2)
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, reaction₀ dc (y,u) = 0) →
      ∀ e : Space, ⟪e,Y.current y⟫ = 0 →
      ⟪e,readE (A y)⟫ = chargeUnit ε * Velocity.response (calibrated x) Y G y e := by
  intro Y G A
  let D := scatter dc.profile.data 0
  let E := scatter dc.profile.data 2
  obtain ⟨a,b⟩ := opposed dc
  filter_upwards [launch_force r p,current_value dc,a,b,
    Lp.coeFn_add (α 0 • D + α 2 • E) (intercept dc),
    Lp.coeFn_add (α 0 • D) (α 2 • E), Lp.coeFn_smul (α 0) D,Lp.coeFn_smul (α 2) E]
    with y u h i j k n t s z e o
  obtain ⟨_,_,i⟩ := i
  obtain ⟨_,_,j⟩ := j
  change ⟪e,readE ((α 0 • D + α 2 • E + intercept dc) y)⟫ = _
  change D y = _ at i
  change E y = _ at j
  change current₀ dc y = electricMap (Y.current y) at h

  rw [k,Pi.add_apply,n,Pi.add_apply,t,s,Pi.smul_apply,Pi.smul_apply,i,j,h]
  simp only [map_add,map_smul,map_neg,read_source,inner_add_right,real_inner_smul_right,
    inner_neg_right,o,mul_zero,neg_zero,add_zero,zero_add]
  exact u z e

/-- Vanishing of the full current coefficient would imply a purely
macroscopic identity, independent of all six scattering rates. -/
theorem necessary (r : Measurement dc) (p : ∀ i, 0 ≤ α i)
    (h : affine dc (α 0) (α 2) = 0) :
    let Y := J.state w Λ (S (w/Λ))
    let G := LaunchStress.magnetic v w Λ
    ∀ᵐ y, (∀ᵐ u ∂Species.μ, reaction₀ dc (y,u) = 0) →
      ∀ e : Space, ⟪e,Y.current y⟫ = 0 →
        Velocity.response (calibrated x) Y G y e = 0 := by
  intro Y G
  obtain ⟨z,i⟩ := exists_current dc
  have q := (current_active dc.profile.data z i).1
  filter_upwards [current_transverse r p,Lp.coeFn_zero Fiber 2 (volume : Measure Space)]
    with y j a g e m
  have b := j g e m
  rw [h,a,Pi.zero_apply,map_zero,inner_zero_right] at b
  exact (mul_eq_zero.mp b.symm).resolve_left q

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
