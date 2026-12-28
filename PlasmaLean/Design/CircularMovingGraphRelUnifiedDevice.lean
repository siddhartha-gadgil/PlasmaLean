/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedProof

/-! # The ten-second pulse with a common field on the marked tori -/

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

open Conduction Conduction.PlanarResponse.Opening



def Device.UnifiedSurveys {τ b : ℝ} (dev : Device τ b) (ε width η γ : ℝ) : Prop :=
  ∀ θ₀ : ℝ, 0 < θ₀ → ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits dev.v θ ∧
    ∀ {c : ℝ} (x : Zone dev.a c 1) (y : Zone dev.a c 0.9),
      Stability.Unified dev x y ε θ width η γ

/-- The launch equilibrium, pointwise transform in the protected core,
marked operating records, instantaneous current bounds and survey logs
hold with a single field for each admissible layer-supported change
of the launch preserving the specified moments. -/
theorem ten_second_unified (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ η γ : ℝ, 0 < η → 0 < γ → ∀ width ∈ Ioc (0:ℝ) (SI.light*20), ∀ M : ℝ, ∃ d : Device τ b,
        M < d.l ∧ d.RangeReport a κ ρ h U B η γ width ∧
        AllWidths d Gyro.epsVac width η γ ∧ PeakPrescribed d Gyro.epsVac width η γ ∧
        d.CombinedSurveys Gyro.epsVac width η γ ∧ d.UnifiedSurveys Gyro.epsVac width η γ := by
  obtain ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,choose⟩ := ten_second_combined τ b pt pb
  refine ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro η γ pη pg width pw M
  obtain ⟨d,big,w,all,canonical,old⟩ := choose η γ pη pg width pw M
  refine ⟨d,big,w,all,canonical,old,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,surveys,_⟩ := w
  intro θ₀ pos
  obtain ⟨θ,m,fit,s⟩ := surveys θ₀ pos
  exact ⟨θ,m,fit,fun {_} x y =>
    (s x y _ Gyro.eps_pos).unified Gyro.eps_pos fit all⟩


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
