/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensorFamily

/-! # A fixed sensor for existence and intrinsic control for every metered run -/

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

/-- Establish existence at a single fixed sensor and control all other
solutions satisfying the uncut pulse and energy equations. -/
theorem ten_second_uncut_readings (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∃ C : ℝ, ∃ pc : 0 < C, ∃ P₀ > 0, ∃ N ≥ 0,
    ∀ ε > (0:ℝ), ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ P₀ X ∧
    ∃ p : 0 ≤ C+10*N,
    let D := max A (Collision.A+7000)
    let s := Sensors.radial _ p D (le_max_right ..)
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.UnifiedSurveys ε width η γ ∧
      (∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
        Reacting x y pulsePermeability d.v d.H ∧ LaunchJumps x y ε d.v d.H) ∧
      FixedAperture d ε width η γ pc.le P₀ N X A s ∧
      ∃ common : KineticFamily d.a pc.le P₀ N,
        CommonReadings d ε width η γ pc.le P₀ N X A common ∧
        CommonApertures d ε width η γ pc.le P₀ N X A common ∧
        UncutReadings d ε width η γ pc.le P₀ N X A common := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,g⟩ := ten_second_fixed_aperture τ b pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,C,pc,P₀,pp,N,hn,?_⟩
  intro ε he
  obtain ⟨X,px,A,pa,eq,p,h⟩ := g ε he
  refine ⟨X,px,A,pa,eq,p,?_⟩
  intro D s η γ width pη pg pw M
  obtain ⟨d,big,ha,wall,sh,jump,ideal,all,launch,fixed,common,k,m⟩ := h η γ width pη pg pw M
  exact ⟨d,big,ha,wall,sh,jump,ideal,all,launch,fixed,common,k,m,m.uncut⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
