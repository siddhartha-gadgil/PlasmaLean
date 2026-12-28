/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossFamily

/-! # Gross photon costs and local gain on the measured device -/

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

open Conduction



/-- For the prescribed grey law one control volume can be chosen
before the launch coefficient, scale, input perturbations and runs.
Both inward and outward energy per volume decay at least as inverse
size. Even charging all incident light leaves a strict local gain. -/
theorem ten_second_gross_light (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            ∃ (D : Set Space) (A : ℝ), Grey.ControlVolume σ D A ∧
              ∀ᶠ χ : ℝ in 𝓝[>] 0, 0 < χ ∧ 64*F*χ < 0.1 ∧
                ∀ᶠ Λ in atTop, d.Radiant σ Λ F ∧ d.Assisted σ Λ F ∧ d.Accounted σ Λ F χ A D := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := ten_second_assisted τ b pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,gs,F,pF,get,runs⟩ :=
    choose η pη M
  obtain ⟨D,A,w⟩ := Grey.control_volume pσ
  refine ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,gs,F,pF,D,A,w,?_⟩
  filter_upwards [get 1 zero_lt_one] with χ hχ
  have pay := hχ.2.trans_le (min_le_right _ _)
  exact ⟨hχ.1,pay,Device.gross_family pσ w runs hχ.1 pay⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
