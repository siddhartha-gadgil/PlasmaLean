/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionRatio

/-! # Every-time control of meridional band averages against winding current -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
variable {M h : ℝ}

/-- The spatial mean of *absolute* currents over parallel cuts in a band.
The denominator is the width of the band in metres. -/
def bandMean (h t : ℝ) :=
  (∫ η in band h (SI.light*Λ), ‖amperes r t η‖) / volume.real (band h (SI.light*Λ))

def signedMean (h t : ℝ) :=
  (∫ η in band h (SI.light*Λ), amperes r t η) / volume.real (band h (SI.light*Λ))

def displacementMean (h t : ℝ) :=
  (∫ η in band h (SI.light*Λ), coulombs r t η) / volume.real (band h (SI.light*Λ))

theorem signed_le_absolute (h t : ℝ) : |signedMean r h t| ≤ bandMean r h t := by
  rw [signedMean,bandMean,abs_div,abs_of_nonneg measureReal_nonneg,← Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) measureReal_nonneg

theorem band_ratio (he : 0 < ε) (sg : Sample.Singular L rate)
    (ph : 0 < h) (pl : 0 < Λ) (cb : CollarBound v M Λ)
    {A : ℝ} (a : A ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 10) :
    bandMean r h t ≤ ratio ε M h A * |(SI.light*Λ) / magneticUnit ε * A| := by
  have pd := mul_pos light_pos pl
  rw [bandMean,band_length pd ph,ratio_identity he ph pd a]
  have j := setIntegral_le_integral (amperes_integrable r he pl ht).norm
    (s:=band h (SI.light*Λ)) (ae_of_all _ (fun _ => norm_nonneg _))
  refine (div_le_div_of_nonneg_right (j.trans (absolute_amperes r he sg pl cb ht))
    (by positivity)).trans_eq ?_
  field_simp [light_pos.ne']

theorem band_balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    {t u : ℝ} (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u) :
    (∫ a in t..u, signedMean r h a) = displacementMean r h t - displacementMean r h u := by
  let S := band h (SI.light*Λ)
  have i : Integrable (Function.uncurry (amperes r))
      ((volume.restrict (Ioc t u)).prod (volume.restrict S)) := by
    exact (amperes_space_time r he ready.1 ht hu).mono_measure
      (Measure.prod_mono le_rfl Measure.restrict_le_self)
  unfold signedMean displacementMean
  rw [intervalIntegral.integral_of_le le,integral_div,integral_integral_swap i,
    ← sub_div,← integral_sub (coulombs_int r w ready.1 ht).restrict
      (coulombs_int r w ready.1 hu).restrict]
  congr 1
  apply integral_congr_ae
  filter_upwards [section_balance r w he ready ht hu le] with η e
  rw [← intervalIntegral.integral_of_le le,e.2]

/-- This is a sensitivity statement in the parameterized model. Varying
permittivity also varies permeability. At prescribed vacuum constants,
increasing the size alone does not make this bound tend to zero. -/
theorem ratio_permittivity_limit (M h A : ℝ) :
    Tendsto (fun ε => ratio ε M h A) atTop (𝓝 0) := by
  have p : Tendsto (fun ε : ℝ => magneticUnit ε) atTop (𝓝 0) := by
    simpa [magneticUnit,electricUnit] using
      ((tendsto_const_nhds (x := (10:ℝ)^20 * Fusion.keV)).div_atTop
        (tendsto_id : Tendsto (fun ε : ℝ => ε) atTop atTop)).sqrt.div_const SI.light
  simpa [ratio] using (p.const_mul (carrierSI * M)).div_const (h * |A|)


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
