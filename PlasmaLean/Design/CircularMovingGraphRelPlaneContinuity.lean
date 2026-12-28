/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPlaneCharge

/-! # Continuity and localization of charge in physical units -/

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

open scoped NNReal
open Flights GraphMetric.Dilation

open Sample

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)


open Column

theorem net_off (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) → netSI r t z = 0 := by
  filter_upwards [r.phase_off ht] with z a hz
  rw [netSI]
  by_cases w : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · rw [(a hz).first i,neutral_moment x ht,mul_zero]
    rw [(a hz).second w i,neutral_moment y ht,mul_zero]
  rw [(a hz).outside w,moment_zero,mul_zero]

theorem net_window (sg : Sample.Singular L rate)
    (sm : ContDiff ℝ ∞ ψ) (ht : t ∈ Icc (0:ℝ) 10) :
    (∫ z, ψ z * netSI r t z) = (∫ z, ψ z * netSI r 0 z) +
      ∫ u in (0:ℝ)..t, ∫ z, fderiv ℝ ψ z (densitySI r u z) := by
  let B : Space →L[ℝ] Space := SI.light • ContinuousLinearMap.id ℝ Space
  have a (z : Space) : B (Spatial.back z) = z := smul_inv_smul₀ light_pos.ne' z
  have k := physical_window r (signed_source 1) sg (sm.comp B.contDiff) ht
  have d (z : Space) : fderiv ℝ (ψ ∘ B) (Spatial.back z) =
      (fderiv ℝ ψ z).comp B := by
    rw [fderiv_comp _ (sm.differentiable (by simp) _) (B.differentiable _),
      B.fderiv,a]
  have e (u : ℝ) (z : Space) : fderiv ℝ ψ z (densitySI r u z) =
      chargeFactor * fderiv ℝ (ψ ∘ B) (Spatial.back z) (motion (charges 1) (r.phase u z)) := by
    rw [d,ContinuousLinearMap.comp_apply,density_motion,map_smul,smul_eq_mul]
    change _ = chargeFactor * fderiv ℝ ψ z (SI.light • _)
    rw [map_smul,smul_eq_mul,← mul_assoc]
    rfl
  have b (u : ℝ) (z : Space) : ψ z * netSI r u z =
      chargeFactor * ((ψ ∘ B) (Spatial.back z) * countMoment (charges 1) (r.phase u z)) := by
    rw [Function.comp_apply,a,netSI,mul_left_comm]
  simp only [b,e,integral_const_mul,intervalIntegral.integral_const_mul,k,mul_add]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
