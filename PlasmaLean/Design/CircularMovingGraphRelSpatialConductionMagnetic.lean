/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticField

/-! # Synchronized ten-second scenarios with high interior magnetic field -/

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

open Metric Axis

end Conduction
open Conduction

/-- The reference amplitude and protected magnetic field can be forced
above arbitrary thresholds M and A at a fixed physical ε. The same
machine has the specified small relative conduction and population
bounds. Its axis tube is fixed in reference space, independently of
the finite family of settings, errors and physical size. -/
theorem ten_second_magnetic_conduction (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (h U : ℝ), 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ A M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ A < magneticUnit ε * (d.l/2) ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios ∧ d.NetScenarios ∧
        UniformPopulation d.v ∧
        (∀ Λ ≥ (26:ℝ), PopulationAt d.v U Λ) ∧
        (∀ᶠ Λ : ℝ in atTop, RelativeDesign d h ε η Λ) ∧
        Synchronized d h U ε η ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop, MagneticTube d r Λ := by
  obtain ⟨a,K,ρ,pρ,choose⟩ := high_strength_devices pt pb
  obtain ⟨h,ph,band⟩ := uniform_band pρ
  let U := 4*twoFaceCost K/countFloor ρ
  have pu : 0 < U := div_pos (mul_pos (by norm_num) (twoFaceCost_pos _)) (countFloor_pos pρ)
  refine ⟨a,h,U,ph,pu,?_⟩
  intro ε η he pη A M
  obtain ⟨d,ea,full,sh,strength,big⟩ :=
    choose (max M (max (threshold τ ε η h ρ K) ((2*A)/magneticUnit ε)))
  obtain ⟨big,q⟩ := max_lt_iff.mp big
  obtain ⟨large,u⟩ := max_lt_iff.mp q
  have target : A < magneticUnit ε * (d.l/2) := by
    linarith only [(div_lt_iff₀ (magnetic_positive he)).mp u]
  have pop : ∀ Λ ≥ (26:ℝ), PopulationAt d.v U Λ := fun _ hl => sh.population d pρ hl
  have design := sh.tuned d pt pρ ph he pη large (band d.wall sh)
  have burn : d.RobustBurn := d.robust_burn full
  have s := d.scenarios burn
  have n := s.with_transport d
  have p : ∀ᶠ Λ : ℝ in atTop, PopulationAt d.v U Λ := (eventually_ge_atTop 26).mono pop
  exact ⟨d,ea,big,target,full,d.ten_seconds,burn,s,n,population_of_eventually pu p,pop,
    design,synchronized he n p design,strength,strength_tube d strength⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
