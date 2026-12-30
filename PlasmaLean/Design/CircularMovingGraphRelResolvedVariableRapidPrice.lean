/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRapidForceMoving

/-! # Rate dependence of the force price at high collision frequency -/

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

open Gross.Tree.Kinetic

open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
open Occupation.Variable
variable {B : Space → Space} {k : Collar B} {R : Measure Book}
    {K C P V σ ρ η ζ ξ Θ H : ℝ} {i : Fin 4} {D U : Set Space} {r : Measurement d}

open Gross.Tree.Kinetic.Joint

variable {T : Set Space} {j : PulseSpecies}

variable {ℓ a₀ N Q H₀ G : ℝ}

namespace Rapid
open Interface
variable {O : Set Space} {t X₀ X₁ : ℝ}

def combinedPrice (X₀ X₁ t : ℝ) :=
  X₀ / Real.sqrt t + X₁ / (Real.sqrt t * Real.sqrt (Real.sqrt t))

theorem exposure_div (b : Family J x (Spatial.chargeUnit ε) M 10) (L V η ζ ξ H t : ℝ) :
    exposurePrice b L V η ζ ξ (H / Real.sqrt t) =
      exposurePrice b L V η ζ ξ H / Real.sqrt (Real.sqrt t) := by
  unfold exposurePrice
  rw [div_mul_eq_mul_div,← mul_div_assoc,Real.sqrt_div' _ (Real.sqrt_nonneg _),
    mul_div_assoc]

theorem combined_le (p : 1 ≤ t) (j : 0 ≤ X₁) :
    combinedPrice X₀ X₁ t ≤ (X₀+X₁) / Real.sqrt t := by
  have h := Real.one_le_sqrt.mpr p
  have f := Real.one_le_sqrt.mpr h
  rw [combinedPrice,add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left j (one_pos.trans_le h)
    (le_mul_of_one_le_right (Real.sqrt_nonneg _) f))

end Rapid
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
