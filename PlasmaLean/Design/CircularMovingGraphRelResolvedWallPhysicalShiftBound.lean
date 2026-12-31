/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftBoundVolume

/-! # A rate-independent spatial price for full thermal records -/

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

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l C : ℝ}
    {Q : Fin 4 → Measure Book}

variable {A R : Set Space}

/-- One spatial price across all four thermal species, all scattering amplitudes
and all path realizations. Entry and termination are counted once each. -/
def spatialPrice (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :=
  (crowd b L).toReal +
    (stockCap b L + ENNReal.ofReal (WallBirth.removal b.P) * (10 * stockCap b L)).toReal +
    (10 * stockCap b L).toReal

theorem spatial_price (r : Physical d L hi α K) (o : Cuts.Regular D)
    (q : Process D r.system i P) (m : MeasurableSet A) (u : volume A ≠ ⊤) :
    P.real {z | (z first).2.1 ∈ A} + P.real {z | (z last).2.1 ∈ A} +
      (occupied D r.system i 0 10).real {z | z.2.1 ∈ A} ≤ spatialPrice b L * volume.real A := by
  rw [mul_comm, spatialPrice, mul_add, mul_add]
  exact add_le_add (add_le_add (entry_price r o q m u) (exit_price r o q m u))
    (occupancy_price r o i m u)

/-- The constant is fixed before the smoothing width, size, scattering,
thermal process and measurable spatial test. -/
theorem spatial_bound (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (_a : b.Q ≤ L) :
    ∃ C > (0 : ℝ), ∀ {w Λ F K : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField}
      {hi : Rel.Collision.A + 7000 ≤ F} {d : Loaded b W S w Λ} {α : Fin 6 → ℝ}
      (r : Physical d L hi α K) {D : Set Space}, Cuts.Regular D →
      ∀ {i : Fin 4} {P : Measure Book}, Process D r.system i P →
      ∀ {A : Set Space}, MeasurableSet A → volume A ≠ ⊤ →
      P.real {z | (z first).2.1 ∈ A} + P.real {z | (z last).2.1 ∈ A} +
        (occupied D r.system i 0 10).real {z | z.2.1 ∈ A} ≤ C * volume.real A := by
  refine ⟨spatialPrice b L + 1, ?_, ?_⟩
  · unfold spatialPrice
    positivity
  intro w Λ F K W S hi d α r D o i P q A m u
  exact (spatial_price r o q m u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) measureReal_nonneg)

end Shift
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
