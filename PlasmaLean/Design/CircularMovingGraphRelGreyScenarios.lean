/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGreyFamily

/-! # One device with charged grey transfer and the empty-start obstruction -/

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

/-- A local result on the protected inner tube of each sufficiently
large realization. The frequency-integrated transfer model imposes
its own absorption law. The conclusion is uniform over prescribed
finite lists of settings, the noise profiles and all choices of
their records, using a single mode coefficient χ. -/
theorem ten_second_grey (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            (∀ A E : ℝ, 0 < A → 0 < E → ∀ᶠ χ : ℝ in 𝓝[>] 0,
              0 < χ ∧ 32*χ < min A 0.1 ∧ 52*F*χ < min E 0.1) ∧
            ∀ᶠ Λ in atTop, d.Radiant σ Λ F := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := Conduction.magnetic_family pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,full,_,_,ten,burn,n,sync,σ,pσ,get⟩ :=
    choose Gyro.epsVac η Gyro.eps_pos pη (max M (4/magneticUnit Gyro.epsVac))
  obtain ⟨big,v⟩ := max_lt_iff.mp big
  have target : 2 < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive Gyro.eps_pos)).mp v]
  have g := n.with_gross d
  exact ⟨d,ea,big,large,target,full,ten,burn,n,g,g.with_envelope d,sync,σ,pσ,
    gyro_scenarios pt pη large target sync (get.mono fun _ z => ⟨z.1,z.2.1⟩),
    Device.radiant_family target (get.mono fun _ z => z.2.1)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
