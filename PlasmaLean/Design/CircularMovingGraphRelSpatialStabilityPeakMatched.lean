/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFixed

/-! # Actual measured pulses with a kinetic radius preceding every field target -/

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

/-- Specialization of the common support theorem at the physical
permittivity. The work and momentum bounds are chosen before all
winding targets, error goals and auxiliary cutoffs. -/
theorem ten_second_preset (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
      Homogeneous x ∧ Homogeneous y ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) → ∃ X ≥ 0, ∃ A > 0,
    ∀ η γ width : ℝ, 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ ∃ ha : d.a = a,
      let x' : Zone d.a c 1 := ha.symm ▸ x
      let y' : Zone d.a c 0.9 := ha.symm ▸ y
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ d.UnifiedSurveys Gyro.epsVac width η γ ∧
      Reacting x' y' pulsePermeability d.v d.H ∧ LaunchJumps x' y' Gyro.epsVac d.v d.H ∧
    ∀ θ₀ > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) θ₀, Stability.Fits d.v θ ∧
      ∀ minD minL e b' z f u : ℝ,
        0 < e → 0 < b' → 0 < z → 0 < f → 0 < u →
        ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
          d.SupportedWitnesses x' y' Gyro.epsVac θ width η γ α Λ minD minL e b' z f u σ X A := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,common,choose⟩ := ten_second_common_support τ b pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,?_⟩
  intro c hc
  obtain ⟨x⟩ := a.zone hc (show (1:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
  obtain ⟨y⟩ := a.zone hc (show (0.9:ℝ) ∈ Icc 0.9 1 by constructor <;> norm_num)
  refine ⟨x,y,⟨x.performance,x.vlasov⟩,⟨y.performance,y.vlasov⟩,?_⟩
  obtain ⟨_,_,_,_,_,law⟩ := common x y
  intro α active
  obtain ⟨X,px,A,pa,_,same⟩ := law _ Gyro.eps_pos α active
  refine ⟨X,px,A,pa,?_⟩
  intro η γ width pη pg pw M
  obtain ⟨d,big,ha,full,sh,jump,ideal,read,all⟩ := choose _ η γ width Gyro.eps_pos pη pg pw M
  obtain ⟨r,g,actual⟩ := same d ha full jump read
  refine ⟨d,big,ha,full,sh,jump,ideal,all,r,g,?_⟩
  intro θ₀ p
  obtain ⟨θ,i,fit,_⟩ := all θ₀ p
  exact ⟨θ,i,fit,fun minD minL _ _ _ _ _ pe pb pz pf pu =>
    actual.supported fit minD minL pe pb pz pf pu⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
