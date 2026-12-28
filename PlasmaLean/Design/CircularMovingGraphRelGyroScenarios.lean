/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGyroWitness

/-! # The transparent loss test and the operational conclusion on the same experiment -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

variable {τ b c ρ σ h η U δ Λ e m z f frac joules gap : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {α : Fin 6 → ℝ}

/-- Common physical scales for every finite list of settings at the
reference vacuum permittivity. In the conditional test gross power is
fully lost and only the nonnegative exhaust can be changed. -/
def GyroScenarios (d : Device τ b) (h U η ρ σ : ℝ) : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    (∀ c, LaunchJumps (x c) (y c) Gyro.epsVac d.v d.H ∧
      d.RobustOperation (x c) (y c) Gyro.epsVac d.markedCuts) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ e m z f frac joules gap : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
        0 < frac → 0 < joules → 0 < gap →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        MagneticBall d ρ Λ ∧ MagneticTube d σ Λ ∧
        RelativeDesign d h Gyro.epsVac η Λ ∧ PopulationAt d.v U Λ ∧ U/(SI.light*Λ) < gap ∧
        ∀ i, d.NetReadyFor (x (w i)) (y (w i)) Gyro.epsVac (α i) e m z f frac joules δ Λ ∧
          TestedAt d (x (w i)) (y (w i)) ρ σ (α i) e m z f frac joules gap h η δ Λ

theorem gyro_scenarios {κ : ℝ≥0} (pt : 0 < τ) (pη : 0 < η)
    (large : threshold τ Gyro.epsVac η h ρ κ < d.l)
    (target : 2 < magneticUnit Gyro.epsVac * (d.l/2))
    (sync : Synchronized d h U Gyro.epsVac η)
    (tubes : ∀ᶠ Λ in atTop, MagneticBall d ρ Λ ∧ MagneticTube d σ Λ) :
    GyroScenarios d h U η ρ σ := by
  obtain ⟨x,y,k,s,test⟩ := sync
  refine ⟨x,y,k,s,?_⟩
  intro ι _ w α pos e m z f frac joules gap pe pm pz pf pn pj pg
  have small (i : ι) := d.gross_size (x (w i)) pn pj
  filter_upwards [test ι w α pos e m z f frac joules gap pe pm pz pf pn pj pg] with δ scales
  filter_upwards [tubes,d.exit_size pn,eventually_all.mpr small,scales] with Λ u ex g a
  refine ⟨u.1,u.2,a.1,a.2.1,a.2.2.1,?_⟩
  intro i
  obtain ⟨j,rec⟩ := a.2.2.2 i
  exact ⟨j,rec.tested u.1 u.2 pt pη large target (g i) ex⟩

end Conduction

open Conduction

/-- The geometric and kinetic conclusions hold in the original
finite-pulse model. The same histories cannot satisfy the indicated
balance if one adds transparent cyclotron emission. -/
theorem ten_second_gyro_test (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ η : ℝ, 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ Gyro.epsVac η h ρ κ < d.l ∧
        2 < magneticUnit Gyro.epsVac * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ d.TenSeconds ∧
        d.RobustBurn ∧ d.NetScenarios ∧ d.GrossScenarios ∧ d.ExitScenarios ∧
        Synchronized d h U Gyro.epsVac η ∧
        ∃ σ : ℝ, 0 < σ ∧ GyroScenarios d h U η ρ σ := by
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
    gyro_scenarios pt pη large target sync (get.mono fun _ z => ⟨z.1,z.2.1⟩)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
