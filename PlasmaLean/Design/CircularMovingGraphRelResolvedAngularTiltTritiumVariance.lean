/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumDivergence

/-! # A uniform lower bound for the quadrupole contribution to velocity variance -/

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


namespace Tritium
open Velocity LaunchStress

variable {D : Matched.Seed} {r l N : ℝ} {a : Space} {c : Slots → ℝ} {b : Slots → Space}

theorem weight_pos (D : Matched.Seed) (l : ℝ) : 0 < Velocity.W D l := by
  unfold Velocity.W radiusMoment
  apply div_pos _ (by norm_num)
  apply D.positive ((weight_radial D l).continuous.mul (by fun_prop))
  · intro x
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  intro x h
  have m : 0 < reciprocal D.mass l x := inv_pos.mpr (Collision.H_pos D.mass_pos _)
  exact mul_pos (pow_pos m _) (pow_pos (norm_pos_iff.mpr h) _)

theorem quadratic_weight (g : Invariant D.packet.f) (hr : 0 < r) (hl : 0 < l)
    (pos : ∀ y, 0 ≤ Layer.density D.packet r l N a c b y)
    {e : Space} (n : ‖e‖ = 1) :
    -(2/5) * N * Velocity.W D l ≤ tensor c b e * W₂ D l := by
  have h := (weight_radial D l).continuous
  let := D.prob
  have j : Integrable (fun u => radial2 D.mass l u * ‖u‖^4) D.law :=
    D.radial.integrable (h.mul (by fun_prop))
  have k := (show Integrable (fun u => radial2 D.mass l u * ‖u‖^2) D.law from
    D.radial.integrable (h.mul (by fun_prop))).const_mul N
  have m := j.const_mul (tensor c b e)
  have s := integral_nonneg_of_ae (μ:=D.law) (f:=fun u =>
      N * (radial2 D.mass l u * ‖u‖^2) + tensor c b e * (radial2 D.mass l u * ‖u‖^4))
    (by
      filter_upwards [ShapeBound.sphere g hr hl pos n] with u a
      have r : 0 ≤ radial2 D.mass l u := sq_nonneg _
      convert mul_nonneg a (mul_nonneg r (sq_nonneg ‖u‖)) using 1
      ring)
  rw [integral_add k m,integral_const_mul,integral_const_mul] at s
  unfold Velocity.W W₂ radiusMoment
  linarith

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
