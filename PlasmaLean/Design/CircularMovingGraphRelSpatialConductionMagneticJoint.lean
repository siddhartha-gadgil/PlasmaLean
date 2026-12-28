/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticTransfer

/-! # Joint selection for pointwise and mean magnetic tests -/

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

/-- One family realizes the pointwise high-field tube, the common RMS
ball and the ball detecting the current requirement, together with all
synchronized launch and release guarantees. The squared-field allowance
is fixed independently of the prescribed conduction tolerance. -/
theorem comparison_family {τ b δ : ℝ} (pd : 0 < δ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧
      ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ M : ℝ, ∃ d : Device τ b,
        d.a = a ∧ M < d.l ∧ threshold τ ε η h ρ κ < d.l ∧
        CompleteWall d.a pulsePermeability b d.v d.H ∧ Shape κ ρ d.v d.H ∧
        CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H) ∧
        d.TenSeconds ∧ d.RobustBurn ∧ d.NetScenarios ∧ Synchronized d h U ε η ∧
        TraceComparison pulsePermeability 512696.52288 δ d.v d.H ∧
        ∃ (w : Space) (s r : ℝ), 0 < s ∧ 0 < r ∧ ∀ᶠ Λ : ℝ in atTop,
          ComparisonBall d δ w s Λ ∧ MagneticBall d ρ Λ ∧ MagneticTube d r Λ ∧
          RelativeDesign d h ε η Λ ∧ PopulationAt d.v U Λ := by
  obtain ⟨a,K,ρ,pρ,choose⟩ := compared_devices pd pt pb
  obtain ⟨h,ph,band⟩ := uniform_band pρ
  let U := 4*twoFaceCost K/countFloor ρ
  have pu : 0 < U := div_pos (mul_pos (by norm_num) (twoFaceCost_pos _)) (countFloor_pos pρ)
  refine ⟨a,K,ρ,h,U,pρ,ph,pu,?_⟩
  intro ε η he pη M
  obtain ⟨d,ea,full,cmp,sh,strength,big⟩ := choose (max M (threshold τ ε η h ρ K))
  obtain ⟨big,large⟩ := max_lt_iff.mp big
  have pop : ∀ᶠ Λ : ℝ in atTop, PopulationAt d.v U Λ :=
    (eventually_ge_atTop 26).mono fun _ hl => sh.population d pρ hl
  have design := sh.tuned d pt pρ ph he pη large (band d.wall sh)
  have burn : d.RobustBurn := d.robust_burn full
  have net := (d.scenarios burn).with_transport d
  obtain ⟨r,pr,tube⟩ := strength_tube d strength
  obtain ⟨w,s,ps,comp⟩ := comparison_protected d cmp
  exact ⟨d,ea,big,large,full,sh,strength,d.ten_seconds,burn,net,synchronized he net pop design,
    cmp,w,s,r,ps,pr,comp.and ((sh.magnetic_ball d pρ strength).and (tube.and (design.and pop)))⟩

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
