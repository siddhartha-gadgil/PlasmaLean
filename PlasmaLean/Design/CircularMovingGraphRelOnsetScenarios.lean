/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOnsetFamily

/-! # Two distinct ways of meeting the high-field heat requirement -/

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


/-- Every sufficiently large realization admits both launches. The
absorption law is imposed. With empty initial rays the amended
power ceiling pays for the missing early return. The cost bound can
be made arbitrarily small by changing the coefficient χ. -/
theorem ten_second_assisted (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            (∀ E : ℝ, 0 < E → ∀ᶠ χ : ℝ in 𝓝[>] 0,
              0 < χ ∧ 64*F*χ < min E 0.1) ∧
            ∀ᶠ Λ in atTop, d.Radiant σ Λ F ∧ d.Assisted σ Λ F := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := ten_second_grey τ b pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,gs,F,pF,_,runs⟩ :=
    choose η pη M
  refine ⟨d,ea,big,large,target,full,ten,burn,n,g,e,sync,σ,pσ,gs,F,pF,?_,
    runs.mono fun _ r => ⟨r,r.assisted⟩⟩
  intro E pE
  have a : Tendsto (fun χ : ℝ => 64*F*χ) (𝓝[>] 0) (𝓝 0) := by
    have b : Continuous (fun χ : ℝ => 64*F*χ) := by fun_prop
    have c := b.tendsto (0:ℝ)
    simpa only [mul_zero] using c.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, a.eventually (gt_mem_nhds (lt_min pE (by norm_num :
    (0:ℝ) < 0.1)))] with χ h k
  exact ⟨h,k⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
