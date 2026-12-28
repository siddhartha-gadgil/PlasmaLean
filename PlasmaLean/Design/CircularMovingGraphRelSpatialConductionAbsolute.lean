/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionInventory

/-! # Current bounds independent of field amplitude and momentum cutoff -/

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

/-- Launch electron density times the elementary charge and light speed. -/
def carrierSI : ℝ := 10^20 * 1.602176634e-19 * SI.light

theorem carrierSI_pos : 0 < carrierSI := by
  unfold carrierSI
  have h := light_pos
  positivity

theorem unit_weight (i : Fin 6) :
    |charges 1.602176634e-19 i| = 1.602176634e-19 * carrierWeight i := by
  fin_cases i <;> norm_num [charges,carrierWeight]

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- Uniform subluminal speed, with no reference to a phase-space bound. -/
theorem density_carriers (t : ℝ) (z : Space) :
    ‖densitySI r t z‖ ≤ carrierSI * carriers (r.phase t z) := by
  rw [carriers,countMoment,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((carrier_int (r.phase t z)).const_mul carrierSI)
  filter_upwards [r.traces.box t (Spatial.back z)] with p hp
  have pos : 0 ≤ Operation.restore r.cells t z p := hp.1
  rw [norm_smul,norm_smul,Real.norm_of_nonneg light_pos.le,Real.norm_eq_abs,
    abs_mul,unit_weight,abs_of_nonneg (mul_nonneg (by norm_num) pos)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right light_pos.le (Average.V_bound (masses_pos p.1) p.2)) ?_).trans_eq ?_
  · unfold carrierWeight
    positivity
  · unfold carrierSI MeteredRun.phase
    ring

theorem absolute_flow (he : 0 < ε) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z, ‖flow r t z‖) ≤ 2 * carrierSI *
      volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  have a : ∀ᵐ z, ‖flow r t z‖ ≤
      S.indicator (fun z => carrierSI * carriers (r.phase t z)) z := by
    filter_upwards [off r he ht] with z hz
    by_cases e : z ∈ S
    · rw [indicator_of_mem e]
      apply le_trans _ (density_carriers r t z)
      unfold flow
      split
      · exact PiLp.norm_apply_le _ _
      simp
    rw [indicator_of_notMem e]
    simp [flow,hz e]
  refine (integral_mono_ae (flow_slice r he pl ht).1.norm
    (((carriers_integrable r t).const_mul _).indicator m) a).trans ?_
  rw [integral_indicator m,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (carriers_collar r sg pl ht).2
    carrierSI_pos.le).trans_eq (by ring)

theorem absolute_amperes (he : 0 < ε) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {M : ℝ} (cb : CollarBound v M Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ η, ‖amperes r t η‖) ≤ 2 * carrierSI * (M * (SI.light*Λ)^2) :=
  (plane_norm (flow_slice r he pl ht).1).trans ((absolute_flow r he sg pl ht).trans
    (mul_le_mul_of_nonneg_left cb (mul_nonneg (by norm_num) carrierSI_pos.le)))

theorem absolute_throughput (he : 0 < ε) (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {M : ℝ} (cb : CollarBound v M Λ) :
    (∫ η, throughput r η) ≤ 10 * (2 * carrierSI * (M * (SI.light*Λ)^2)) := by
  have i := (amperes_space_time r he pl (by simp : (0:ℝ) ∈ Icc 0 10)
    (by simp : (10:ℝ) ∈ Icc 0 10)).norm
  rw [show (∫ η, throughput r η) = ∫ z, ‖Function.uncurry (amperes r) z‖
    ∂(volume.restrict (Ioc (0:ℝ) 10)).prod volume from (integral_prod_symm _ i).symm,
    integral_prod _ i]
  let K := 2 * carrierSI * (M * (SI.light*Λ)^2)
  refine (setIntegral_mono_on i.integral_prod_left
    (show IntegrableOn (fun _ : ℝ => K) (Ioc 0 10) from integrable_const _)
    measurableSet_Ioc (fun t ht => absolute_amperes r he sg pl cb
      (Ioc_subset_Icc_self ht))).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num [K]


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
