/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSelection

/-! # Measured ten-second pulses with closed-time support independent of cutoff -/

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




/-- For one calibrated device and zone pair the same work and momentum
bounds cover all tolerances, all requested lower bounds on the kinetic
cutoff and dilation, and all sufficiently small launch changes. -/
theorem ten_second_supported (τ b η γ : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (pη : 0 < η) (pg : 0 < γ) {width : ℝ} (pw : width ∈ Ioc (0:ℝ) (SI.light*20))
    (minField : ℝ) :
    ∃ d : Device τ b, minField < d.l ∧ d.Ideal ∧ d.UnifiedSurveys Gyro.epsVac width η γ ∧
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∃ X ≥ 0, ∃ A > 0, ∀ minD minL e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.SupportedWitnesses x y Gyro.epsVac θ width η γ α Λ minD minL e b' z f u σ X A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,choose⟩ := ten_second_unified τ b pt pb
  obtain ⟨d,big,rpt,_,_,_,all⟩ := choose η γ pη pg width pw minField
  obtain ⟨_,_,_,_,full,_⟩ := rpt
  obtain ⟨_,bd⟩ := SheetRun.trace_bound d.wall
  refine ⟨d,big,d.ideal,all,?_⟩
  intro θ₀ p
  obtain ⟨θ,i,fit,live⟩ := all θ₀ p
  refine ⟨θ,i,fit,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy,r,test⟩ := d.ten_seconds.2 c hc
  exact ⟨x,y,hx,hy,r,(test Gyro.epsVac Gyro.eps_pos).1,
    fun _ pos => (live x y).supported full (Stability.Peak.jump_of_trace bd) pos⟩


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
