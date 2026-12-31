/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnCalibration
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnPatches

/-! # A static gain test requiring no propagation distance -/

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

namespace Fast
open Stability (AtTime CellsClose homogeneous slabMeasure homogeneous_lp)
variable {Y : ℝ → RelJump.Square} {D : Set Space} {t B : ℝ}
    {Z : Pulse.Exterior.Profile} {V : ℝ → Cell}
variable {A R n : ℝ} {z : Zone v.a c n} {s : ℝ} {U : Set Space}

/-- The electron stock in the variables of the kinetic equation,
computed directly from the matched preparation. -/
def inventorySize (x : Zone v.a c 1) (J : Gaps u) (ε w Λ : ℝ)
    (S : ℝ → Ray.MatrixField) :=
  ∫ a : Space, ∫ p : Space,
    launch x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (a,2,p)

theorem launch_count (d : Loaded b W S w Λ) {r : d.Evolution L hi α}
    {U : ℝ → Space → Cell} (tr : r.Traced U) :
    Stability.electrons U Λ = inventorySize x J ε w Λ S / Λ^3 := by
  have eq := d.count_eq tr
  rw [Setup.particles, integral_const_mul, Setup.change_units (fun y => rawCount y 2),
    WallPhysical.count] at eq
  have k := mul_left_cancel₀ (pow_ne_zero 3 Spatial.light_pos.ne')
    (mul_left_cancel₀ (by norm_num : (10:ℝ)^20 ≠ 0) eq)
  rw [Stability.electrons,k]; rfl

/-- Monotonicity counts only positive reaction events. -/
theorem burn_le (r : Physical d L hi α K)
    (fd : volume D ≠ ⊤) (j : U ⊆ D) (ht : t ∈ Icc 0 10) :
    Stability.burn v.a.p b.P r.cells U t ≤ Stability.burn v.a.p b.P r.cells D t := by
  obtain ⟨i,m⟩ := Stability.count_int (b:=v.a.p) r.packed_cells fd ht
  have k := (Stability.count_int (b:=v.a.p) r.packed_cells
    (ne_top_of_le_ne_top fd (measure_mono j)) ht).1
  exact intervalIntegral.integral_mono_on ht.1 k i fun w _ =>
    integral_mono_measure (Measure.restrict_mono j le_rfl)
      (ae_of_all _ fun y => (Operation.event_bound v.a.p (r.packed_cells.packed w y)).1) (m w)

/-- A reference yield with the whole correction region removed already
pays for *all* the electrons, including those in the transition. -/
def Surplus (_d : Loaded b W S w Λ) (y : Zone v.a c 0.9) : Prop :=
  16.398 * (50 * inventorySize x J ε w Λ S) <
    17589 * referenceYield x y Λ (expand Λ W)ᶜ 10

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
