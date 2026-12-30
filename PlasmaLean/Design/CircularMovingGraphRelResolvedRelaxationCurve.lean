/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCrossover

/-! # Limiting quartic coefficient at a fixed exposure -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

variable (d : BalancedPulse b W S w Λ L F hi rate)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : MaxwellGroup.State →L[ℝ] H}
variable {x₁ x₂ : ℝ}
variable {η z : ℝ}

def curve (P : MaxwellGroup.State →L[ℝ] H) (x y s : ℝ) :=
  energyRate ‖P (secant l x y s)‖

def peak (P : MaxwellGroup.State →L[ℝ] H) (x y : ℝ) :=
  energyRate ‖P (tangent l x y)‖

theorem curve_zero (P : MaxwellGroup.State →L[ℝ] H) (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    Tendsto (curve l P x₁ x₂) (𝓝[>] 0) (𝓝 (peak l P x₁ x₂)) :=
  (((P.continuous.continuousAt.tendsto.comp (secant_zero l p q)).norm).pow 2).const_mul _

theorem curve_top (P : MaxwellGroup.State →L[ℝ] H) (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    Tendsto (curve l P x₁ x₂) atTop (𝓝 0) := by
  have h := ((P.continuous.continuousAt.tendsto.comp
    (secant_top l p q)).norm.pow 2).const_mul (pressureUnit * SI.light^3 / 2)
  rw [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact h

theorem curve_cont (P : MaxwellGroup.State →L[ℝ] H) (p : 0 ≤ x₁) (q : 0 ≤ x₂) :
    ContinuousOn (curve l P x₁ x₂) (Ioi 0) :=
  continuousOn_const.mul ((P.continuous.comp_continuousOn (secant_cont l p q)).norm.pow 2)

theorem energyRate_strict {u v : ℝ} (h : 0 ≤ u) (k : u < v) :
    energyRate u < energyRate v :=
  mul_lt_mul_of_pos_left (pow_lt_pow_left₀ k h (by decide : 2 ≠ 0)) unit_pos

theorem curve_strict (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    StrictAntiOn (curve d.profile.data P x₁ x₂) (Ioi 0) :=
  fun _ a _ b e => energyRate_strict (norm_nonneg _) (secant_decreases d h p q k a b e)

theorem curve_below (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) (a : 0 < s) :
    curve d.profile.data P x₁ x₂ s < peak d.profile.data P x₁ x₂ :=
  energyRate_strict (norm_nonneg _) (secant_below d h p q k a)

theorem peak_pos (h : Visible (current₀ d) P)
    (p : 0 ≤ x₁) (q : 0 ≤ x₂) (k : 0 < x₁+x₂) :
    0 < peak d.profile.data P x₁ x₂ :=
  energyRate_pos (tangent_pos d h p q k)

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
