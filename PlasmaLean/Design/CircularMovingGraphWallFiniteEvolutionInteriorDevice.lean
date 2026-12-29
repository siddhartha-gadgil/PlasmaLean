/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelUnifiedExistence
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorCoil

/-! # The same reference wall for ideal motion and the measured reacting pulse -/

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

theorem Device.interior_pulses {τ b : ℝ} (d : Device τ b) :
    InteriorPulses d.v d.H d.W pulsePermeability 512696.52288 461426.870592 :=
  d.wall.pulses pulsePermeability_pos (by norm_num)

/-- Two different evolutions on one reference device. The ideal
solution need not model the reacting kinetic experiment. -/
theorem ten_second_motion (τ b η γ : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (pη : 0 < η) (pg : 0 < γ) {width : ℝ} (pw : width ∈ Ioc (0:ℝ) (SI.light*20))
    (minField : ℝ) :
    ∃ d : Device τ b, minField < d.l ∧ d.Ideal ∧
    InteriorPulses d.v d.H d.W pulsePermeability 512696.52288 461426.870592 ∧
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002,
      ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y Gyro.epsVac d.v d.H ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∀ minD e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.Witnesses x y Gyro.epsVac θ width η γ α Λ minD e b' z f u σ := by
  obtain ⟨d,big,i,h⟩ := ten_second_witnesses τ b η γ pt pb pη pg pw minField
  exact ⟨d,big,i,d.interior_pulses,h⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
