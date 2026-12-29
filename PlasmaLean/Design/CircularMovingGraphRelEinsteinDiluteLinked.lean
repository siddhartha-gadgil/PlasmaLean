/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteProtected
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxScan
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticMaximum

/-! # Physical linked winding and absolute cost of a small field -/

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


namespace Device

open Bath.Burn.Rel.Einstein Grey

variable {τ b c a Λ : ℝ} {d : Device τ b}
open LaunchSI
open Conduction

/-- Nonzero winding reference for simultaneous cuts. Only the incident
field enters its toroidal circulation, as verified in `linked_winding`. -/
def physicalLinked (d : Device τ b) (a Λ : ℝ) :=
  LaunchSI.factor a Λ * linked d.v d.H pulsePermeability

theorem linked_pos (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    0 < |d.physicalLinked a Λ| :=
  abs_pos.mpr (mul_ne_zero (factor_pos ha pl).ne' (Relaxation.linked_ne d))

theorem linked_scaling (d : Device τ b) (ha : 0 < a) (Λ : ℝ) :
    d.physicalLinked a Λ = a^2 * linkedSI d (Gyro.epsVac/a^2) Λ ∧
    d.physicalLinked a Λ = a * linkedSI d Gyro.epsVac Λ := by
  unfold physicalLinked linkedSI
  constructor
  · rw [(factor_eq ha Λ).1,mul_assoc]
  rw [(factor_eq ha Λ).2,mul_assoc]

theorem linked_winding (d : Device τ b) (ha : 0 < a) (pl : 0 < Λ) :
    d.physicalLinked a Λ =
      toroidalPeriod (volumeField (permeability Gyro.epsVac) (d.physicalCurrent (size_pos ha pl)))
        (size a Λ • d.v.S) (size a Λ • d.v.w) 0 / permeability Gyro.epsVac := by
  have k (A : AnglePoint →L[ℝ] Space) (z : AnglePoint) :
      (size a Λ • A) z = size a Λ • A z := rfl
  have eq : torusMap (size a Λ • d.v.S) (size a Λ • d.v.w) =
      size a Λ • torusMap d.v.S d.v.w := torusMap_dilate _ _ _
  rw [(d.dilute_winding ha pl).field,physicalLinked,Conduction.linked]
  simp only [toroidalPeriod,torusForm,eq,incidentField,fderiv_const_smul_field,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply,Pi.smul_apply,Dilation.back,
    Function.comp_apply,inv_smul_smul₀ (size_pos ha pl).ne',k,real_inner_smul_left,
    real_inner_smul_right,intervalIntegral.integral_const_mul]
  rw [← mul_div_assoc,mul_div_right_comm (LaunchSI.factor a Λ),← current_multiplier ha]
  ring

/-- The field at one point of the actual outer surface times the
absolute current on one sheet is independent of dilution at fixed Λ.
The product is strictly positive for every pair of angles. -/
theorem sheet_cost {B : Space → Space} (ha : 0 < a) (pl : 0 < Λ)
    (j : d.DiluteLaunch a Λ B (size_pos ha pl)) (q : AnglePoint) (φ : ℝ) :
    let K := SI.light * (d.l * ‖d.F q‖) *
      |meridional (torusMap d.v.R d.v.z) d.v.G φ / pulsePermeability|
    0 < K ∧ ‖B (size a Λ • torusMap d.v.S d.v.w q)‖ * |d.firstSheet a Λ φ| = Λ*K := by
  intro K
  have p := d.wall.pressure.1
  have n := outer_strength_pos d q
  have h := magnetic_positive Gyro.eps_pos
  refine ⟨mul_pos (mul_pos light_pos (mul_pos p n)) (d.inner φ).1,?_⟩
  rw [(j.traces q).2,side_eq (size_pos ha pl),outer_total,
    norm_smul,norm_smul,Real.norm_of_nonneg (strength_pos ha).le,Real.norm_of_nonneg p.le,
    j.periods.magnitude,j.periods.enclosed,abs_mul,abs_of_pos (factor_pos ha pl),
    (factor_eq ha Λ).2]
  unfold K LaunchSI.strength
  field_simp

/-- A field ceiling over the outer face forces each physical sheet
current to grow at least linearly in Λ on a fixed reference device. -/
theorem sheet_tradeoff (d : Device τ b) :
    ∃ k > (0:ℝ), ∀ {a Λ M : ℝ} {B : Space → Space} (ha : 0 < a) (pl : 0 < Λ),
      d.DiluteLaunch a Λ B (size_pos ha pl) →
      (∀ q, ‖B (size a Λ • torusMap d.v.S d.v.w q)‖ ≤ M) →
      ∀ φ ψ, Λ*k ≤ M*|d.firstSheet a Λ φ| ∧ Λ*k ≤ M*|d.lastSheet a Λ ψ| := by
  let k := SI.light * (d.l * ‖d.F 0‖) *
    |meridional (torusMap d.v.R d.v.z) d.v.G 0 / pulsePermeability|
  have p : 0 < k :=
    mul_pos (mul_pos light_pos (mul_pos d.wall.pressure.1 (outer_strength_pos d 0))) (d.inner 0).1
  refine ⟨k,p,?_⟩
  intro a Λ M B ha pl j cap φ ψ
  have e := (sheet_cost ha pl j 0 0).2
  have h : Λ*k ≤ M*|d.firstSheet a Λ 0| :=
    e.symm.le.trans (mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _))
  have u := eq_neg_of_add_eq_zero_left (j.periods.cancellation φ ψ)
  have v := eq_neg_of_add_eq_zero_left (j.periods.cancellation 0 ψ)
  rw [u,abs_neg]
  rw [v,abs_neg] at h
  exact ⟨h,h⟩

end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
