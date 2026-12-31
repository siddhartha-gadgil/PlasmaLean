/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnTest
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAbsorbed

/-! # High-rate gain from a static test, at fixed scale -/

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

/-- The gap is a static yield surplus. There is no lower bound on a
light-travel time, or on the distance from a boundary, in this test. -/
theorem Chamber.gain (g : Chamber d L hi) (cover : Covers b y) (fl : L ≤ F)
    (mw : MeasurableSet W) (profit : Surplus d y) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, ∀ {K} (r : Physical d L hi α K),
      Stability.Absorbed Λ r.cells (Stability.released v.v Λ v.a.p b.P r.cells 10) ∧
      16.398 < 17589 * Fusion.keV *
        (10^20 * (SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b.P r.cells 10) /
        (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) := by
  let D := (expand Λ W)ᶜ
  have m : MeasurableSet D := (mw.preimage (by fun_prop)).compl
  let B := 16.398 * (50 * inventorySize x J ε w Λ S)
  let N := referenceYield x y Λ D 10
  have n : B < 17589 * N := profit
  have p : 0 < (17589 * N - B) / 17589 := div_pos (sub_pos.mpr n) (by norm_num)
  filter_upwards [g.cuts cover fl mw p] with α j K r
  have t : (10 : ℝ) ∈ Icc 0 10 := by norm_num
  have e := (abs_lt.mp (j r D m Subset.rfl 10 t)).1
  change -((17589 * N - B) / 17589) < interior v Λ b.P r.cells D 10 - N at e
  have a : B < 17589 * interior v Λ b.P r.cells D 10 := by linarith only [e]
  have b' := d.startup r.traces
  have j : 16.398 * (50 * Stability.electrons r.cells Λ) <
      17589 * Stability.released v.v Λ v.a.p b.P r.cells 10 := by
    rw [launch_count d r.traces,Stability.released,← mul_div_assoc,← mul_div_assoc,
      ← mul_div_assoc]
    apply (div_lt_div_iff_of_pos_right (pow_pos d.length 3)).mpr
    exact a.trans_le (mul_le_mul_of_nonneg_left
      (add_le_add (burn_le r (Sharp.inner_finite v d.length) inter_subset_right t)
        (burn_le r (Sharp.shell_finite v d.length) inter_subset_right t)) (by norm_num))
  refine ⟨b'.gain j,?_⟩
  rw [b'.calibrated d.length]
  exact (b'.gain j).gain

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
