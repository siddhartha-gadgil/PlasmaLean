/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeWave
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSheet

/-! # Integrating the incident cone against a moving pressure sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace Sheet
open Stress
open scoped Classical

open MaxwellGroup
open MaxwellGroup.Kirchhoff Bath.Burn.Rel.Flight.Species

open ConeGeometry
open scoped ENNReal

def radial (φ : ℝ → ℝ≥0∞) (r : ℝ) := ENNReal.ofReal r⁻¹ * φ r

theorem radial_meas {φ : ℝ → ℝ≥0∞} (m : Measurable φ) : Measurable (radial φ) := by
  unfold radial
  fun_prop

variable {φ : ℝ → ℝ≥0∞} {a : Space → ℝ≥0∞}

theorem polar (y : Space) (m : Measurable φ) (d : Measurable a) :
    (∫⁻ θ : Ray, ∫⁻ t in Ioi (0:ℝ),
      ENNReal.ofReal t * φ t * a (y - t • (θ:Space)) ∂volume ∂sphereLaw) =
    ∫⁻ x, radial φ ‖y-x‖ * a x := by
  have k : Measurable (fun x : Space => radial φ ‖x‖ * a (y-x)) :=
    ((radial_meas m).comp measurable_norm).mul (by fun_prop)
  have s : MeasurePreserving (fun x => y-x) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)
  have j := s.lintegral_comp
    (f := fun x => radial φ ‖x‖ * a (y-x)) k
  simp only [sub_sub_cancel] at j
  rw [j,TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi k]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
  have h : 0 < t := pt
  simp only [radial,show Module.finrank ℝ Space = 3 by simp [Space],norm_smul,
    Real.norm_of_nonneg h.le,show ‖(θ:Space)‖ = 1 by simp,mul_one]
  norm_num
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg t),sq,mul_inv_cancel_right₀ h.ne']


variable {F : Plane → Space} {S : ℝ}

theorem radial_sheet (c : ContDiff ℝ 2 F) (X : Space) (m : Measurable φ)
    (z : ∀ t ∉ Ioc 0 S, φ t = 0) :
    (∫⁻ q, ENNReal.ofReal (faceJac F q) * radial φ ‖F q-X‖ ∂cellMeasure) = wave F S X φ := by
  have cf := c.continuous
  have mb : MeasurableSet (ConeGeometry.band F X 0 (S^2)) :=
    (show Measurable (fun q => ‖F q-X‖^2) by fun_prop) measurableSet_Ioc
  rw [wave_cell c S X m,← lintegral_indicator mb]
  apply lintegral_congr
  intro q
  by_cases j : q ∈ ConeGeometry.band F X 0 (S^2)
  · rw [indicator_of_mem j]; rfl
  have o : ‖F q-X‖ ∉ Ioc 0 S := fun r =>
    j ⟨sq_pos_of_pos r.1,pow_le_pow_left₀ r.1.le r.2 2⟩
  rw [indicator_of_notMem j,radial,z _ o,mul_zero,mul_zero]

end Sheet
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
