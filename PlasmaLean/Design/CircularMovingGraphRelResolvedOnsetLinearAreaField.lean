/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetLinearAreaCurrent

/-! # All-rate area-order growth of the matched field and electric energy -/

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


variable {r : Measurement d}

/-- Comparison against the stationary launch with the *same* current.
The L² cost squared uses the transition-layer volume scale even for an
arbitrary time dependence of the scattered angular coefficients. -/
theorem field_area_linear (m : Measured r y K C₀) (ht : t ∈ Icc (0:ℝ) 10) :
    let U := field v d.width d.length
    ‖forced U (fun s => -d.evolution.J s) t - U‖^2 ≤
      4 * areaLoad b L C₀ * (w+13) * Λ^2 * t^2 := by
  let A := areaLoad b L C₀ * (w+13) * Λ^2
  have p : 0 ≤ A := (sq_nonneg _).trans (area_launch m)
  have j : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 10),
      ‖-d.evolution.J s - -current₀ d‖ ≤ 2 * Real.sqrt A := by
    filter_upwards [area_source m] with s h
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_neg,two_mul]
    exact add_le_add (Real.le_sqrt_of_sq_le h) (Real.le_sqrt_of_sq_le (area_launch m))
  have a := forced_difference (u:=field v d.width d.length) (v:=field v d.width d.length)
    (t:=t) (g:=fun s => -d.evolution.J s) (j:=fun _ => -current₀ d)
    d.evolution.whole.timeInt.neg.intervalIntegrable intervalIntegrable_const
  rw [fixed d ht.1,sub_self] at a
  dsimp only
  rw [a]
  refine (pow_le_pow_left₀ (norm_nonneg _) (forced_bound j ht) 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt p]
  unfold A
  ring

/-- The prefactor is independent of both length scales and the scattering
strengths whenever the same bulk comparison constant is available. -/
theorem electric_area (m : Measured r y K C₀) (ht : t ∈ Icc (0:ℝ) 10) :
    electricJoules d t ≤
      (2 * pressureUnit * SI.light^3 * areaLoad b L C₀) * (w+13) * Λ^2 * t^2 := by
  let U := field v d.width d.length
  let A := forced U (fun s => -d.evolution.J s) t
  have n : ‖project A‖ ≤ ‖A-U‖ := by
    have j := (project.le_opNorm (A-U)).trans
      (mul_le_of_le_one_left (norm_nonneg _) electric_projection)
    rwa [map_sub,show project U = 0 from launch_magnetic d,sub_zero] at j
  rw [electricJoules,← projection_integral]
  refine (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) n 2).trans (field_area_linear m ht))
    (by norm_num [pressureUnit,Fusion.keV,SI.light] :
      0 ≤ pressureUnit * SI.light^3 / 2)).trans_eq ?_
  ring

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
