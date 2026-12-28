/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakExistence
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCoercive

/-! # The nonlinear potential energy bound on the measured device -/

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

/-- The shape bound concerns the finite-amplitude fixed-wall ideal energy
at launch. It is independent of the kinetic parameters after release. -/
def Device.Minimum {τ b : ℝ} (d : Device τ b) :=
  WallPath.Nonlinear.Coercive d.v d.H pulsePermeability 512696.52288 461426.870592
    d.i d.o d.Ψ d.W d.C

theorem Device.coercive {τ b : ℝ} (d : Device τ b) : d.Minimum :=
  WallPath.Nonlinear.coercive d.wall pulsePermeability_pos.le (by norm_num) (by norm_num)

/-- At the same winding, wall and calibration the two-interface ideal
potential energy has a local minimum. Each sufficiently large physical
dilation admits the supported measured pulse. -/
theorem ten_second_minimum (τ b η γ : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (pη : 0 < η) (pg : 0 < γ) {width : ℝ} (pw : width ∈ Ioc (0:ℝ) (SI.light*20))
    (minField : ℝ) :
    ∃ d : Device τ b, minField < d.l ∧ d.Ideal ∧ d.Minimum ∧ d.UnifiedSurveys Gyro.epsVac width η γ ∧
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∃ X ≥ 0, ∃ A > 0, ∀ minD minL e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.SupportedWitnesses x y Gyro.epsVac θ width η γ α Λ minD minL e b' z f u σ X A := by
  obtain ⟨d,large,ideal,rest⟩ := ten_second_supported τ b η γ pt pb pη pg pw minField
  exact ⟨d,large,ideal,d.coercive,rest⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
