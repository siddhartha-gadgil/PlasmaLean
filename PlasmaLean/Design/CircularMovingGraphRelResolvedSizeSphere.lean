/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeCriterion

/-! # An absolute lower bound on physical radius for two-sided electron crossing caps -/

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

open CrossingSize
namespace Measurement
variable (r : Measurement d)

variable (h : d.Preserved y r.cells)
include h

theorem sphere_cap_iff (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ)) :
    let o := (SI.light*Λ) • U
    r.ElectronCap (Gross.sphereChart o ρ) (ball o ρ) frac ↔
      3 * distance x / 2 ≤ frac * ρ := by
  dsimp only
  have c := (Gross.ball_chart ((SI.light*Λ) • U) j.1 le_rfl).smooth
  rw [r.cap_iff h (r.physical_sphere h k j) c measurableSet_ball
    (subset_closure.trans (r.physical_ball h k j)),IsotropicFlux.sphere_area,
    Gross.ball_volume _ j.1.le]
  have a := j.1
  rw [← mul_le_mul_iff_right₀ (show 0 < 4 * Real.pi * ρ^2 / 3 by positivity)
    (b := 3 * distance x / 2) (c := frac * ρ)]
  constructor <;> intro i <;> linarith only [i]

theorem sphere_floor (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ))
    (p : r.ElectronCap (Gross.sphereChart ((SI.light*Λ) • U) ρ)
      (ball ((SI.light*Λ) • U) ρ) frac) :
    1070259075.06 ≤ frac * ρ := by
  have a := (r.sphere_cap_iff h k j).mp p
  linarith only [distance_lower x,a]

/-- At one percent, the radius is at least 107 million kilometres.
The gross cap counts repeated crossings in either direction. -/
theorem sphere_one_percent (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ))
    (p : r.ElectronCap (Gross.sphereChart ((SI.light*Λ) • U) ρ)
      (ball ((SI.light*Λ) • U) ρ) 0.01) :
    107025907506 ≤ ρ := by
  linarith only [r.sphere_floor h k j p]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
