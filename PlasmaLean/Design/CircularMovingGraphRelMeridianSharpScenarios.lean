/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpFamily

/-! # Absolute charge budgets with the ten-second device scenarios -/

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


/-- The current fraction, absolute charge budget and resolution can be
chosen independently. The sharp bound controls every measurable modulation
of magnitude at most one on each fixed central meridional half-plane. -/
theorem ten_second_prescribed_of_slabs (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b)
    (slabs : ∀ κ ρ, 0 < ρ → ∃ B > (0:ℝ), GlobalSlabs κ ρ B) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ η γ : ℝ, 0 < η → 0 < γ → ∀ width ∈ Ioc (0:ℝ) (SI.light*20), ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        Sections.chargeThreshold ρ Gyro.epsVac γ B < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.NeutralTransport ∧ d.NeutralProfiles ∧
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
  obtain ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,choose⟩ := prescribed_family pt pb slabs
  refine ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro η γ pη pg width pw M
  obtain ⟨d,ea,big,large,e,full,sh,strength,ten,neutral,burn,n,sync,safe,joint,σ,pσ,get⟩ :=
    choose Gyro.epsVac η γ Gyro.eps_pos pη pg width pw (max M (4/magneticUnit Gyro.epsVac))
  obtain ⟨big,v⟩ := max_lt_iff.mp big
  have target : 2 < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive Gyro.eps_pos)).mp v]
  have g := n.with_gross d
  have law : ∀ᶠ Λ in atTop, Sections.Currents d κ ρ Gyro.epsVac Λ := by
    filter_upwards [get] with Λ z using z.2.2.1
  have samples : ∀ᶠ Λ in atTop, Sections.Typical d Gyro.epsVac η Λ := by
    filter_upwards [get] with Λ z using z.2.2.2.1
  have r := get.mono fun _ z => z.2.2.2.2
  have resp : ∀ᶠ Λ in atTop, Sections.Responses d Gyro.epsVac η Λ := by
    filter_upwards [law,r] with Λ a b using Sections.responses a b.sharp
  obtain ⟨F,pF,_,runs⟩ := Device.radiant_family target (get.mono fun _ z => z.2.1)
  obtain ⟨D,A,w⟩ := Grey.control_volume pσ
  refine ⟨d,ea,big,large,e,target,full,sh,strength,ten,neutral,neutral.profiles,
    neutral.performance,neutral.preassigned,burn,n,g,g.with_envelope d,sync,
    coexist Gyro.eps_pos r,common_readings Gyro.eps_pos r,safe,joint,
    σ,pσ,gyro_scenarios pt pη large target sync (get.mono fun _ z => ⟨z.1,z.2.1⟩),
    F,pF,D,A,w,?_⟩
  have a : Tendsto (fun χ : ℝ => 64*F*χ) (𝓝[>] 0) (𝓝 0) := by
    have b : Continuous (fun χ : ℝ => 64*F*χ) := by fun_prop
    simpa only [mul_zero] using (b.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, a.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 0.1))] with χ h k
  exact ⟨h,k,samples.and (resp.and (law.and (r.and
    (Device.gross_family pσ w (runs.mono fun _ t => ⟨t,t.assisted⟩) h k))))⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
