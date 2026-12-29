/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitLimits

/-! # Averaging outward motion against the physical velocity distribution -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace SurfaceExit

theorem expected_charge (x : Zone v.a c 1) {t : ℝ} (ht : t ∈ I) (i : Fin 4)
    (f : Space → ℝ) (z : Space) :
    (∫⁻ p, charge i f (t,z,p) ∂Gross.phase x i t) =
      ‖fderiv ℝ f z‖ₑ * ENNReal.ofReal
        (IsotropicFlux.moment i (fun _ => 1) (Gross.phase x i t) / 4) := by
  have m : Continuous (fun p => max ⟪SI.speed i p,-gradient f z⟫ 0) :=
    (((SI.speed_smooth i).continuous.inner (𝕜:=ℝ)
      (continuous_const (y:=-gradient f z))).max continuous_const)
  have j := phase_integrable (x:=x) ht i m
  have l := ofReal_integral_eq_lintegral_ofReal j
    (ae_of_all _ fun _ => le_max_right _ _)
  simp only [SurfaceExit.charge,cost_eq]
  rw [← l,Crossing.one_quarter x ht i,ENNReal.ofReal_mul (norm_nonneg _)]
  simp [gradient]

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
