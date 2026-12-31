/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFreezeRatioTheorem

/-! # Conservative volume ratios and their dependence on the gain target -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open scoped Classical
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



open Width
variable {δ R Q I : ℝ}

theorem added_le (v : Device τ β) (n : volume W ≠ ⊤) :
    addedStock v W ≤ 129/128 * volume.real W := by
  have e : insideVolume v W + outsideVolume v W = volume.real W :=
    measureReal_inter_add_sdiff v.v.dom.oo.measurableSet n
  rw [addedStock,← e]
  have j : 0 ≤ outsideVolume v W := measureReal_nonneg
  linarith only [j]

theorem stock_nonneg (v : Device τ β) (W : Set Space) : 0 ≤ regularStock v W :=
  add_nonneg measureReal_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)

theorem stock_floor' (v : Device τ β)
    (bw : Bornology.IsBounded W) (mw : MeasurableSet W) :
    Stability.pulseVolume v.v - volume.real W ≤ regularStock v W := by
  have j := stock_floor v one_pos bw mw
  obtain ⟨a,b⟩ := Width.regions v one_pos mw
  rw [referenceStock,a,b] at j
  simpa only [one_pow,one_mul,regularStock] using j

theorem gain_ratio (v : Device τ β) (n : volume W ≠ ⊤) (q : 0 ≤ Q)
    (m : volume.real W < δ * regularStock v W) (z : Q * (129/128) * δ < 16.786-Q) :
    GainCut v W Q := by
  have h : 0 < regularStock v W := lt_of_le_of_ne (stock_nonneg v W) fun r =>
    not_lt_of_ge measureReal_nonneg (by simpa [← r] using m)
  rw [GainCut]
  have i : 0 ≤ volume.real (innerCell v W) := measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left (added_le v n) q,
    mul_lt_mul_of_pos_right z h,mul_le_mul_of_nonneg_left m.le q,i]

theorem gain_options (v : Device τ β) (n : volume W ≠ ⊤) :
    (volume.real W < 0.02347 * regularStock v W → GainCut v W 16.398) ∧
    (volume.real W < 0.11814 * regularStock v W → GainCut v W 15) ∧
    (volume.real W < 0.67333 * regularStock v W → GainCut v W 10) := by
  refine ⟨fun m => gain_ratio v n ?_ m ?_,fun m => gain_ratio v n ?_ m ?_,
    fun m => gain_ratio v n ?_ m ?_⟩ <;> norm_num

theorem heat_ratio (v : Device τ β) (n : volume W ≠ ⊤) (q : 0 ≤ I)
    (m : volume.real W < δ * regularStock v W) (z : (0.00004 * (129/128) + I)*δ ≤ 0.01106) :
    HeatCut v W I := by
  have e : insideVolume v W ≤ volume.real W := measureReal_mono inter_subset_left n
  rw [HeatCut]
  linarith only [added_le v n,mul_le_mul_of_nonneg_left e q,mul_le_mul_of_nonneg_left m.le q,
    m,mul_le_mul_of_nonneg_right z (stock_nonneg v W)]

theorem nominal_cuts (v : Device τ β) (n : volume W ≠ ⊤)
    (m : volume.real W < 0.003157 * regularStock v W) :
    GainCut v W 16.398 ∧ HeatCut v W (heldIn (129/128)) := by
  exact ⟨gain_ratio v n (by norm_num) m (by norm_num),
    heat_ratio v n (by norm_num [heldIn]) m (by norm_num [heldIn])⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
