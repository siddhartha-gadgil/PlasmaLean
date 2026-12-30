/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationStability

/-! # Normalized quartic coefficients for both kinds of electric observation -/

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

/-- A common description of the total and polarized energy records. -/
structure Readout (d : BalancedPulse b W S w Λ L F hi rate)
    {α : Fin 6 → ℝ} (dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3))
    (P : MaxwellGroup.State →L[ℝ] H) (Y : ℝ → ℝ) (M : ℝ) : Prop where
  bound : ‖P‖ ≤ 1
  quartic : M = pressureUnit * SI.light^3 * ‖P (affine d (α 0) (α 2))‖^2 / 8
  energy : ∀ t ∈ Ioc (0:ℝ) 10, Y t / t^2 = energyRate ‖P (velocity dc t)‖

variable {record : ℝ → ℝ} {price : ℝ}

theorem Readout.normalized (h : Readout d dc P record price) (a : 0 < intensity α) :
    price / (intensity α)^2 = energyRate ‖P (normalizedSlope d α)‖ := by
  rw [h.quartic,normalizedSlope,map_smul,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,
    abs_one,abs_of_pos (by positivity : 0 < 2 * intensity α),energyRate]
  ring

theorem Readout.scaled (h : Readout d dc P record price) (a : 0 < intensity α)
    (i : t ∈ Ioc (0:ℝ) 10) :
    record t / ((intensity α)^2*t^4) =
      energyRate ‖P ((intensity α*t)⁻¹ • velocity dc t)‖ := by
  rw [show (intensity α)^2*t^4 = t^2*(intensity α*t)^2 by ring,
    ← div_div, h.energy t i,map_smul,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos a i.1).le),energyRate,energyRate]
  ring

theorem total_readout (r : Measurement dc) (p : ∀ i, 0 ≤ α i) :
    Readout d dc project (electricJoules dc) (coefficient d (α 0) (α 2)) := by
  refine ⟨electric_projection,?_,fun _ _ => energy_identity dc _⟩
  rw [slope_electric dc ((slope_iff d r p).mpr rfl)]
  rfl

theorem window_readout (r : Measurement dc) (m : MeasurableSet D) (u : D ⊆ expand Λ v.W)
    {e : Space} (n : ‖e‖ = 1) :
    Readout d dc (Sensor.probe D e) (Sensor.measuredJoules dc D e r)
      (Sensor.price D e (affine d (α 0) (α 2))) := by
  refine ⟨probe_cap _ n,rfl,?_⟩
  intro t i
  rw [Sensor.measured_eq dc D e r m u (Ioc_subset_Icc_self i)]
  exact meter_identity dc D e t

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
