/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelToroidalPhysical
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityMetered

/-! # Angular current, neutral perturbations and gross light on one device -/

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

namespace Device

variable {τ b : ℝ}

def NeutralRecords (d : Device τ b) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9)
    (ε : ℝ), 0 < ε → Stability.Metered x y d.v d.H d.W ε

theorem neutral_records (d : Device τ b)
    (full : CompleteWall d.a pulsePermeability b d.v d.H) : d.NeutralRecords := by
  obtain ⟨z,hz⟩ := d.inhabited
  have m : (core d.v.R d.v.z).Nonempty :=
    ⟨z,d.pair.inside (subset_closure (d.pair.nest (subset_closure hz)))⟩
  obtain ⟨_,bd⟩ := d.cap
  intro c x y ε he
  have a := Stability.regional d.wall (d.neutral_burn full x y (Spatial.chargeUnit ε))
  have b := Stability.averaged bd a
  have f := Stability.fusing m d.field_continuous b
  exact (Stability.robust m d.field_continuous f).metered bd d.wall d.field_continuous he

end Device

/-- One geometry supports measured neutral perturbations and the original
recorded family. The angular and grey-law assertions refer to the latter.
All normalized probes use the same amplitude and dilation. -/
theorem ten_second_toroidal (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧ d.NeutralRecords ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ ∧
          ∃ F : ℝ, 4 ≤ F ∧
            ∃ (D : Set Space) (A : ℝ), Grey.ControlVolume σ D A ∧
              ∀ᶠ χ : ℝ in 𝓝[>] 0, 0 < χ ∧ 64*F*χ < 0.1 ∧
                ∀ᶠ Λ in atTop, AllResponses d ρ Gyro.epsVac η Λ ∧
                  d.Radiant σ Λ F ∧ d.Assisted σ Λ F ∧ d.Accounted σ Λ F χ A D := by
  obtain ⟨a,κ,ρ,h,U,pr,ph,pu,choose⟩ := Conduction.magnetic_family pt pb
  refine ⟨a,κ,ρ,h,U,pr,ph,pu,?_⟩
  intro η pη M
  obtain ⟨d,ea,big,large,full,sh,_,ten,burn,n,sync,σ,pσ,get⟩ :=
    choose Gyro.epsVac η Gyro.eps_pos pη
      (max (max M (4/magneticUnit Gyro.epsVac)) (threshold τ Gyro.epsVac η ρ ρ κ))
  obtain ⟨big,amp⟩ := max_lt_iff.mp big
  obtain ⟨big,v⟩ := max_lt_iff.mp big
  have target : 2 < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive Gyro.eps_pos)).mp v]
  have g := n.with_gross d
  have r := sh.responses d pt pr Gyro.eps_pos pη amp
  obtain ⟨F,pF,_,runs⟩ := Device.radiant_family target (get.mono fun _ z => z.2.1)
  obtain ⟨D,A,w⟩ := Grey.control_volume pσ
  refine ⟨d,ea,big,large,target,full,ten,d.neutral_records full,burn,n,g,g.with_envelope d,sync,
    σ,pσ,gyro_scenarios pt pη large target sync (get.mono fun _ z => ⟨z.1,z.2.1⟩),
    F,pF,D,A,w,?_⟩
  have a : Tendsto (fun χ : ℝ => 64*F*χ) (𝓝[>] 0) (𝓝 0) := by
    have b : Continuous (fun χ : ℝ => 64*F*χ) := by fun_prop
    simpa only [mul_zero] using (b.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin, a.eventually (gt_mem_nhds (by norm_num :
    (0:ℝ) < 0.1))] with χ h k
  exact ⟨h,k,r.and (Device.gross_family pσ w (runs.mono fun _ t => ⟨t,t.assisted⟩) h k)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
