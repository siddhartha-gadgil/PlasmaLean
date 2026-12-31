/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueInterval
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnGain
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPower

/-! # Profit from the unaltered part of the plasma -/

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

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}
variable {r : Physical d L hi α K} {s : ℝ}

theorem Readings.interior (o : Readings r y η) (ht : t ∈ Icc 0 10) :
    referenceYield x y Λ (expand Λ W)ᶜ t - η * t ≤
      Stability.burn v.a.p b.P r.cells (scaledOuter v.v Λ) t := by
  let D := (expand Λ W)ᶜ ∩ scaledOuter v.v Λ
  have e := (abs_le.mp (o.burn (show D ⊆ _ from inter_subset_left) ht)).1
  have p : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  have a : referenceYield x y Λ D t = referenceYield x y Λ (expand Λ W)ᶜ t := by
    unfold referenceYield D
    rw [inter_assoc, inter_eq_right.mpr p, inter_assoc _ _ (_ \ _),
      inter_eq_right.mpr sdiff_subset]
  rw [a] at e
  exact le_trans (by linarith only [e]) (burn_mono r (show D ⊆ _ from inter_subset_right) ht)

theorem Readings.gain (o : Readings r y η) (p :
    16.398 * (50 * inventorySize x J ε w Λ S) + 17589 * η * 10 <
      17589 * referenceYield x y Λ (expand Λ W)ᶜ 10) :
    Stability.Absorbed Λ r.cells (Stability.released v.v Λ v.a.p b.P r.cells 10) ∧
      16.398 < 17589 * Fusion.keV *
        (10^20 * (SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b.P r.cells 10) /
        (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z) := by
  have t : (10 : ℝ) ∈ Icc 0 10 := by norm_num
  have a := o.interior t
  rw [Stability.burn_union (v:=v.v) d.length r.packed_cells v.a.p 10 t] at a
  have b' := d.startup r.traces
  have j : 16.398 * (50 * Stability.electrons r.cells Λ) <
      17589 * Stability.released v.v Λ v.a.p b.P r.cells 10 := by
    rw [launch_count d r.traces,← mul_div_assoc,← mul_div_assoc,
      div_lt_iff₀ (pow_pos d.length 3)]
    linarith only [p,a]
  refine ⟨b'.gain j,?_⟩
  rw [b'.calibrated d.length]
  exact (b'.gain j).gain

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
