/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueInterior

/-! # Complete debit of heating in the preparation collar -/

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

theorem collar_heat (r : Physical d L hi α K)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) (t : ℝ) :
    alphaRate v.a.p r.cells univ t ≤ alphaRate v.a.p r.cells (expand Λ W)ᶜ t +
      105000 * (Λ ^ 3 * volume.real W) := by
  let E := expand Λ W
  have m : MeasurableSet E := mw.preimage (by fun_prop)
  have i : volume E ≠ ⊤ := (expand_bounded d.length bw).measure_lt_top.ne
  have g := Operation.deposit_meter (P:=b.P) (L:=L) v.a.p b.box
  have e := meter_space r g t
  have a : (∫ z in E, Operation.deposit v.a.p (r.cells t z)) ≤ ∫ _z in E, (105000 : ℝ) :=
    integral_mono e.integrableOn (integrableOn_const i)
      fun z => (g.bound _ (r.packed_cells.packed t z)).2
  rw [setIntegral_const,smul_eq_mul, mul_comm _ (105000 : ℝ)] at a
  unfold E at a
  rw [Setup.scaled_volume d.length mw] at a
  unfold alphaRate
  rw [setIntegral_univ,← integral_add_compl m e,add_comm]
  exact add_le_add le_rfl a

theorem collar_debit (r : Physical d L hi α K)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) (ht : t ∈ Icc 0 10) :
    alphaEnergy v.a.p r.cells univ t ≤ alphaEnergy v.a.p r.cells (expand Λ W)ᶜ t +
      105000 * (Λ ^ 3 * volume.real W) * t := by
  have g := Operation.deposit_meter (P:=b.P) (L:=L) v.a.p b.box
  let C := 105000 * (Λ ^ 3 * volume.real W)
  have i : IntervalIntegrable (alphaRate v.a.p r.cells (expand Λ W)ᶜ) volume 0 t :=
    meter_interval r g ht _
  have m : IntervalIntegrable (fun _ => C) volume 0 t := intervalIntegrable_const
  have j : (∫ _u in (0:ℝ)..t, C) = C*t := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  unfold alphaEnergy
  rw [← j,← intervalIntegral.integral_add i m]
  exact intervalIntegral.integral_mono_on ht.1 (meter_interval r g ht _) (i.add m)
    (fun u _ => collar_heat r bw mw u)

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
