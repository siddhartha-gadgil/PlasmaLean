/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsDevice
public import PlasmaLean.Design.CircularMovingGraphRelPeaksCanonical

/-! # The same device for arbitrarily fine positive resolution -/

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


/-- Combined conclusions with the instrument resolution allowed to vary
after the choice of magnetic amplitude. The compatibility clauses retain
the original launch and diagnostic quantifiers. -/
def Device.RangeReport {τ b : ℝ} (d : Device τ b) (a : Preparation)
    (κ : ℝ≥0) (ρ h U B η γ width : ℝ) : Prop :=
  d.a = a ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
  Sections.chargeThreshold ρ Gyro.epsVac γ B < d.l ∧
  2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
  CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
  CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
  d.TenSeconds ∧ d.NeutralTransport ∧ d.NeutralAllSurveys ∧ d.NeutralProfiles ∧
  d.NeutralPerformance ∧ d.NeutralPreassigned ∧
  d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
  Synchronized d h U Gyro.epsVac η ∧
  Coexist d h ρ Gyro.epsVac η width ∧ CommonReadings d Gyro.epsVac η ∧
  Conduction.PlanarResponse.Opening.Protected d Gyro.epsVac width η γ ∧ Prescribed d Gyro.epsVac width η γ ∧
  ResolvedRanges d Gyro.epsVac width η γ ∧
  ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
    ∃ F : ℝ, 4 ≤ F ∧
      ∃ (D : Set Space) (A : ℝ), Grey.ControlVolume σ D A ∧
        ∀ᶠ χ : ℝ in 𝓝[>] 0, 0 < χ ∧ 64*F*χ < 0.1 ∧
          ∀ᶠ Λ in atTop, Sections.Typical d Gyro.epsVac η Λ ∧
            Sections.Responses d Gyro.epsVac η Λ ∧
            Sections.Currents d κ ρ Gyro.epsVac Λ ∧
            d.MeasuredAt h ρ U Gyro.epsVac η width Λ ∧
            d.Radiant σ Λ F ∧ d.Assisted σ Λ F ∧ d.Accounted σ Λ F χ A D

/-- This theorem does not impose positivity of the collision coefficients.
Each prescribed positive floor works on the same device, with scale and
accuracy subsequently chosen for that floor. -/
theorem ten_second_ranges (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ η γ : ℝ, 0 < η → 0 < γ → ∀ width ∈ Ioc (0:ℝ) (SI.light*20), ∀ M : ℝ, ∃ d : Device τ b,
        M < d.l ∧ d.RangeReport a κ ρ h U B η γ width := by
  obtain ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,choose⟩ := ten_second_prescribed τ b pt pb
  refine ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro η γ pη pg width pw M
  obtain ⟨d,ea,big,large,e,target,full,sh,strength,ten,neutral,all₀,profiles,perf,
    fixed,burn,net,gross,exit,sync,safe,common,prot,joint,rest⟩ :=
    choose η γ pη pg width pw (max M
      (Sections.chargeThreshold ρ Gyro.epsVac η (2 * instantCost snapshotCost κ ρ)))
  obtain ⟨big,w⟩ := max_lt_iff.mp big
  exact ⟨d,big,ea,large,e,target,full,sh,strength,ten,neutral,all₀,profiles,perf,
    fixed,burn,net,gross,exit,sync,safe,common,prot,joint,
    Conduction.PlanarResponse.Opening.Protected.resolved prot sh pr pη w,rest⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
