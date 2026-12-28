/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticCost

/-! # A synchronized high-field family with a common interior ball -/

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

/-- Geometry, population coefficient and RMS volume coefficient are
selected before the target conduction fraction and amplitude. At every
large enough physical size, the same device has a common protected ball,
a pointwise high-field tube, and the relative design and population
estimates. The sufficient amplitude criterion is retained to permit
quantitative tests of this construction. -/
theorem polar_family {τ b : ℝ} (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ ε η h ρ κ < d.l ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε η ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧
          RelativeDesign d h ε η Λ ∧ PopulationAt d.v U Λ := by
  obtain ⟨a,K,ρ,pρ,choose⟩ := polar_devices pt pb
  obtain ⟨h,ph,band⟩ := uniform_band pρ
  let U := 4*twoFaceCost K/countFloor ρ
  have pu : 0 < U := div_pos (mul_pos (by norm_num) (twoFaceCost_pos _)) (countFloor_pos pρ)
  refine ⟨a,K,ρ,h,U,pρ,ph,pu,?_⟩
  intro ε η he pη M
  obtain ⟨d,ea,full,sh,strength,big⟩ := choose (max M (threshold τ ε η h ρ K))
  obtain ⟨big,large⟩ := max_lt_iff.mp big
  have pop : ∀ᶠ Λ : ℝ in atTop, PopulationAt d.v U Λ :=
    (eventually_ge_atTop 26).mono fun _ hl => sh.1.population d pρ hl
  have design := sh.1.tuned d pt pρ ph he pη large (band d.wall sh.1)
  have burn : d.RobustBurn := d.robust_burn full
  have net := (d.scenarios burn).with_transport d
  obtain ⟨r,pr,tube⟩ := strength_tube d strength
  exact ⟨d,ea,big,large,full,sh,strength,d.ten_seconds,burn,net,synchronized he net pop design,
    r,pr,(sh.1.magnetic_ball d pρ strength).and (tube.and (design.and pop))⟩

theorem magnetic_family {τ b : ℝ} (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ ε η h ρ κ < d.l ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ Shape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε η ∧
        ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧
          RelativeDesign d h ε η Λ ∧ PopulationAt d.v U Λ := by
  obtain ⟨a,K,ρ,h,U,pρ,ph,pu,choose⟩ := polar_family pt pb
  refine ⟨a,K,ρ,h,U,pρ,ph,pu,?_⟩
  intro ε η he pη M
  obtain ⟨d,ea,big,large,full,sh,k⟩ := choose ε η he pη M
  exact ⟨d,ea,big,large,full,sh.1,k⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
