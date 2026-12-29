/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorDevice

public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScenarios
public import PlasmaLean.Design.CircularMovingGraphWallCoilMinimum

/-! # One winding for the fixed-wall minimum, kinetic scenarios and measured pulses -/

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



open Stability.Peak

open Rel.Kernel.Local.Reaction (commonParameters)

open WallPath.Nonlinear

namespace Device

variable {τ b : ℝ} (d : Device τ b)

/-- The finite energy comparison uses the particular wall stored in the
device that supplies the kinetic initial datum. -/
def LaunchMinimum : Prop :=
  Coercive d.v d.H pulsePermeability 512696.52288 461426.870592 d.i d.o d.Ψ d.W d.C ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ f g,
    FiniteLift.Regular f → FiniteLift.Regular g → Reduced.distance f g ≤ δ →
    ∃ X Φ, Motion d.i d.o d.Ψ d.W f g X Φ ∧ Size X 1 ∧ Size X ε ∧
      WallPath.Nonlinear.TrialBound d.v d.H X pulsePermeability 512696.52288
        461426.870592 d.W f g d.i d.o d.C

theorem launch_minimum : d.LaunchMinimum :=
  ⟨coercive d.wall pulsePermeability_pos.le (by norm_num) (by norm_num),
    fun _ pe => Reduced.trial_charts d.wall pulsePermeability_pos.le (by norm_num) (by norm_num) pe⟩

end Device

/-- The common reference device may be chosen after fixing the sensor and
the current tolerances. The statements about pulses and scenarios retain
their own quantifiers over physical scales and individual solutions. -/
theorem ten_second_common_device (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∃ C : ℝ, ∃ pc : 0 < C, ∃ P₀ > 0, ∃ N ≥ 0,
    ∀ ε > (0:ℝ), ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ P₀ X ∧
    ∃ p : 0 ≤ C+10*N,
    let D := max A (Collision.A+7000)
    let s := Sensors.radial _ p D (le_max_right ..)
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.LaunchMinimum ∧
      d.TenSeconds ∧ d.RobustBurn ∧ d.ExitScenarios ∧ d.RoundScenarios ∧
      d.UnifiedSurveys ε width η γ ∧
      (∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
        Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y ε d.v d.H) ∧
      FixedAperture d ε width η γ pc.le P₀ N X A s ∧
      ∃ common : KineticFamily d.a pc.le P₀ N,
        CommonReadings d ε width η γ pc.le P₀ N X A common ∧
        CommonApertures d ε width η γ pc.le P₀ N X A common ∧
        UncutReadings d ε width η γ pc.le P₀ N X A common := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,g⟩ := ten_second_uncut_readings τ b pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,?_⟩
  intro ε he
  obtain ⟨X,px,A,pa,eq,p,h⟩ := g ε he
  refine ⟨X,px,A,pa,eq,p,?_⟩
  intro D s η γ width pη pg pw M
  obtain ⟨d,big,ha,wall,sh,jump,ideal,all,launch,fixed,readings⟩ := h η γ width pη pg pw M
  have burn : d.RobustBurn := d.robust_burn wall
  have net := (d.scenarios burn).with_transport d
  have exits := (net.with_gross d).with_envelope d
  exact ⟨d,big,ha,wall,sh,jump,ideal,d.launch_minimum,d.ten_seconds,burn,exits,
    d.round_scenarios burn,all,launch,fixed,readings⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
