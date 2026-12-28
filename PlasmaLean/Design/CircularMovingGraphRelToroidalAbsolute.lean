/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalClosed
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterBounds

/-! # Absolute current paired with any bounded one-form -/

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


open Design.RationalStellarator

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {h M : ℝ} {G : Space → Space}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

/-- Absolute response before spatial integration. This fixes the
representative and allows no cancellation between points. -/
def activity (G : Space → Space) (t : ℝ) (z : Space) :=
  ⟪densitySI r t z,scale (SI.light*Λ) G z⟫

theorem activity_meas (he : 0 < ε) (dm : Measurable (Function.uncurry (density r)))
    (pl : 0 < Λ) {A : Space → Space} (p : Probe v Λ (scale Λ A))
    (e : EqOn (scale Λ A) (scale Λ G) (carrier v Λ)) {t : ℝ} (ht : t ∈ Icc 0 10) :
    AEStronglyMeasurable (activity r G t) volume := by
  have m : Measurable (densitySI r t) := by
    simp_rw [funext (density_restore r he t)]
    exact (dm.comp (show Measurable (fun z : Space =>
      (t,Spatial.back z)) by unfold Spatial.back; fun_prop)).const_smul (ε * electricUnit ε)
  have n : Measurable (scale (SI.light*Λ) A) := by
    rw [funext (scale_back Λ A)]
    exact (p.regular.continuous.measurable.comp
      (show Measurable Spatial.back by unfold Spatial.back; fun_prop)).const_smul SI.light⁻¹
  have mn : Measurable (activity r A t) :=
    continuous_inner.measurable.comp (m.prodMk n)
  refine mn.aestronglyMeasurable.congr ?_
  filter_upwards [off r he ht] with z hz
  simp only [activity]
  by_cases k : z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  · rw [collar_scale] at k
    have mz : Spatial.back z ∈ carrier v Λ :=
      carrier_contains v pl (cthickening_mono (by norm_num : (13:ℝ) ≤ 23) _ k)
    rw [scale_back,scale_back,e mz]
  rw [hz k,inner_zero_left,inner_zero_left]

theorem absolute_activity (he : 0 < ε) (sg : Sample.Singular L rate)
    (pl : 0 < Λ) (ph : 0 < h) (cb : CollarBound v M Λ)
    (bound : ∀ z ∈ MeteredRun.collar v (SI.light*Λ) (SI.light*13),
      ‖scale (SI.light*Λ) G z‖ ≤ (2*h*(SI.light*Λ))⁻¹)
    {t : ℝ} (ht : t ∈ Icc 0 10) (me : AEStronglyMeasurable (activity r G t) volume) :
    Integrable (activity r G t) ∧
    (∫ z, ‖activity r G t z‖) ≤ carrierSI * M / h * (SI.light*Λ) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  let B := (2*h*(SI.light*Λ))⁻¹
  have pb : 0 < B := by have := light_pos; unfold B; positivity
  have a : ∀ᵐ z, ‖activity r G t z‖ ≤
      S.indicator (fun z => (B * carrierSI) * carriers (r.phase t z)) z := by
    filter_upwards [off r he ht] with z hz
    by_cases e : z ∈ S
    · rw [indicator_of_mem e,activity,mul_assoc]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul (bound z e) (density_carriers r t z) (norm_nonneg _) pb.le
    simp [indicator_of_notMem e,activity,hz e]
  have i := ((carriers_integrable r t).const_mul (B*carrierSI)).indicator m
  have j := i.mono' me a
  refine ⟨j,(integral_mono_ae j.norm i a).trans ?_⟩
  rw [integral_indicator m,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((carriers_collar r sg pl ht).2.trans
    (mul_le_mul_of_nonneg_left cb (by norm_num))) (mul_nonneg pb.le carrierSI_pos.le)).trans_eq ?_
  have := light_pos
  unfold B
  field_simp

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
