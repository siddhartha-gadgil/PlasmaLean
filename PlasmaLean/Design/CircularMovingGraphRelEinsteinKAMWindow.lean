/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMModerate

/-! # Moderate-field target and the limitation of the current return proof -/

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


namespace Device

open Bath.Burn.Rel.Einstein Grey

open Conduction

variable {τ b : ℝ} {d : Device τ b}

/-- Sufficient conditions on the final device. The lower threshold
supplies the protected high-field tube; its width is chosen afterwards.
The upper threshold uses the actual axis variation in CoreStrength.
The conjunction rules out obtaining this scale with the calibrated
ReturnData majorants. It does not construct a moderate-field device. -/
theorem moderate_target
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H))
    (g : d.l ∈ Icc (30:ℝ) 11000) :
    (¬ KAMCost.Certified d.l) ∧ d.TenSeconds ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Conduction.peak d Gyro.epsVac ρ ≤ 5300^2 ∧
        ∀ᶠ Λ : ℝ in atTop, MagneticTube d ρ Λ ∧ d.InverseScenarios ρ Λ := by
  have pl := d.wall.pressure.1
  have u : 2 < magneticUnit Gyro.epsVac * (d.l/2) := by
    linarith only [mul_lt_mul_of_pos_right magnetic_scale pl,g.1]
  obtain ⟨ρ,p,cap,h⟩ := moderate_peak a g.2
  obtain ⟨M,_,_,v⟩ := radiant_family u h
  refine ⟨fun c => ?_,d.ten_seconds,ρ,p,cap,?_⟩
  · linarith only [(c.floor pl).1,g.2]
  filter_upwards [h,v,eventually_inverse_cap d ρ cap] with Λ y k f
  exact ⟨y,f M k.bands⟩

/-- The scale in the centered cancellation construction is certified,
even with no requested lower amplitude and any positive current cap. -/
theorem certified_scales {τ : ℝ} (pt : 0 < τ) (A : ℝ) :
    ∃ L : ℝ, 0 < L ∧ A < L ∧ KAMCost.Certified L ∧ 5.6e18 < L ∧
      3.9e17 < magneticUnit Gyro.epsVac * (L/2) := by
  obtain ⟨L,p,g,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ :=
    certified_return τ A pt
  have m := (h univ isOpen_univ (subset_univ _)).2.1
  exact ⟨L,p,g,m,m.floor p⟩


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
