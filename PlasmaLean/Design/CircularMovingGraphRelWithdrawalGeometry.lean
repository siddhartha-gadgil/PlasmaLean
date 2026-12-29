/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalSlice

/-! # Reference electron counts and small relative collar volume -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Withdrawal
open PhotonCost Conduction Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b D : ℝ} (d : Device τ b)

def vessel (D : ℝ) := Dilation.back D ⁻¹' d.W
def coreMass (D : ℝ) := D^3 * volume.real (core d.v.R d.v.z)
def shellMass (D : ℝ) := D^3 * volume.real (core d.v.S d.v.w \ core d.v.R d.v.z) * 0.9
def exposure (D : ℝ) := volume.real (MeteredRun.collar d.v D (SI.light*13))

theorem vessel_finite (p : 0 < D) : volume (vessel d D) ≠ ⊤ :=
  (measure_lt_top_mono subset_closure (Dilation.scale_compact p d.wall.wall.cp).measure_lt_top).ne

theorem core_pos (p : 0 < D) : 0 < coreMass d D := by
  have j : (core d.v.R d.v.z).Nonempty := ⟨_,d.wall.pressure.2.1⟩
  exact mul_pos (pow_pos p _) (ENNReal.toReal_pos (d.v.dom.oi.measure_pos volume j).ne'
    (measure_lt_top_mono subset_closure d.v.dom.ci.measure_lt_top).ne)

theorem shell_nonneg (p : 0 < D) : 0 ≤ shellMass d D :=
  mul_nonneg (mul_nonneg (pow_nonneg p.le _) ENNReal.toReal_nonneg) (by norm_num)

/-- Any finite reading cap can be chosen before the device size.
The bound uses the same device threshold at every pulse time. -/
theorem relative_error (K : ℝ) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ D in atTop, 3*K * exposure d D ≤ δ * (coreMass d D + shellMass d D) := by
  have l := light_pos
  obtain ⟨M,_,h⟩ := Conduction.PlanarResponse.Opening.collar_volume d
    (show 0 ≤ SI.light*13 by positivity)
  have i : 0 < volume.real (core d.v.R d.v.z) := by
    simpa [coreMass] using core_pos d (show (0:ℝ) < 1 by norm_num)
  have p := mul_pos pos i
  filter_upwards [h,eventually_gt_atTop (0:ℝ),eventually_gt_atTop
    (3*|K| * M/(δ * volume.real (core d.v.R d.v.z)))] with D e pd q
  have r := mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mp q.le) (sq_nonneg D)
  calc
    _ ≤ 3*|K| * (D^2*M) := mul_le_mul
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) e
      ENNReal.toReal_nonneg (by positivity)
    _ ≤ δ * coreMass d D := by unfold coreMass; linarith only [r]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (shell_nonneg d pd)) pos.le

end Withdrawal
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
