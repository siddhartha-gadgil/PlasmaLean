/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpScenarios
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupAllSurveys
public import PlasmaLean.Design.CircularMovingGraphRelBandsGlobal

/-! # Ten-second devices with prescribed sharp charge budgets and all surveys -/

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


/-- Every admissible survey on a neutral perturbation can use the same
run for that perturbation. -/
def Device.NeutralAllSurveys {τ b : ℝ} (d : Device τ b) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ θ ∈ Ioc (0:ℝ) η, Stability.Fits d.v θ ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)
        (ε : ℝ), 0 < ε → Stability.SurveyPerformance x y d.v d.H d.W ε θ d.sharp

theorem Device.NeutralTransport.all_surveys {τ b : ℝ} {d : Device τ b}
    (j : d.NeutralTransport) : d.NeutralAllSurveys := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (PhaseData.core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,bd⟩ := d.cap
  intro η p
  obtain ⟨θ,l,f,k⟩ := j η p
  exact ⟨θ,l,f,fun {_} x y ε he =>
    (k x y ε he).all_surveys m bd d.wall d.field_continuous⟩

/-- The sharp absolute transfer, spatial resolution, and current fraction
may be chosen independently. The device also satisfies the uniform neutral
survey guarantee. These two assertions need not use the same perturbation. -/
theorem ten_second_prescribed (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ η γ : ℝ, 0 < η → 0 < γ → ∀ width ∈ Ioc (0:ℝ) (SI.light*20), ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        Sections.chargeThreshold ρ Gyro.epsVac γ B < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.NeutralTransport ∧ d.NeutralAllSurveys ∧ d.NeutralProfiles ∧
        d.NeutralPerformance ∧ d.NeutralPreassigned ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        Coexist d h ρ Gyro.epsVac η width ∧ CommonReadings d Gyro.epsVac η ∧
        Protected d Gyro.epsVac width η γ ∧ Prescribed d Gyro.epsVac width η γ ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            ∃ (D : Set Space) (A : ℝ), Grey.ControlVolume σ D A ∧
              ∀ᶠ χ : ℝ in 𝓝[>] 0, 0 < χ ∧ 64*F*χ < 0.1 ∧
                ∀ᶠ Λ in atTop, Sections.Typical d Gyro.epsVac η Λ ∧
                  Sections.Responses d Gyro.epsVac η Λ ∧
                  Sections.Currents d κ ρ Gyro.epsVac Λ ∧
                  d.MeasuredAt h ρ U Gyro.epsVac η width Λ ∧
                  d.Radiant σ Λ F ∧ d.Assisted σ Λ F ∧ d.Accounted σ Λ F χ A D := by
  obtain ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,choose⟩ :=
    ten_second_prescribed_of_slabs τ b pt pb global_slabs
  refine ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro η γ pη pg width pw M
  obtain ⟨d,ea,big,large,e,target,full,sh,strength,ten,neutral,rest⟩ :=
    choose η γ pη pg width pw M
  exact ⟨d,ea,big,large,e,target,full,sh,strength,ten,neutral,neutral.all_surveys,rest⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
