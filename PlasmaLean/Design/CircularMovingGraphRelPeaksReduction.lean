/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsDevice
public import PlasmaLean.Design.CircularMovingGraphRelPeaksDevice

/-! # Reduction of the full instantaneous readings to narrow transverse inventory -/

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


/-- The angular rates for the simultaneous peak control are strictly
positive. The resolution-range and absolute transfer conclusions in
`RangeReport` still allow general nonnegative angular coefficients. -/
def PeakDevices (τ b : ℝ) : Prop :=
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ h U B : ℝ), 0 < ρ ∧ 0 < h ∧ 0 < U ∧ 0 < B ∧
      GlobalSlabs κ ρ B ∧
      ∀ η γ : ℝ, 0 < η → 0 < γ → ∀ width ∈ Ioc (0:ℝ) (SI.light*20), ∀ M : ℝ, ∃ d : Device τ b,
        M < d.l ∧ d.RangeReport a κ ρ h U B η γ width ∧
        AllWidths d Gyro.epsVac width η γ ∧ PeakPrescribed d Gyro.epsVac width η γ

theorem ten_second_peak_of_narrow (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b)
    {A : ℝ → ℝ → ℝ} (pos : ∀ R K, 0 ≤ A R K) (n : NarrowStock A) :
    PeakDevices τ b := by
  obtain ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,choose⟩ := ten_second_ranges τ b pt pb
  refine ⟨a,κ,ρ,h,U,B,pr,ph,pu,pB,g,?_⟩
  intro η γ pη pg width pw M
  obtain ⟨d,big,w⟩ := choose η γ pη pg width pw
    (max M (Sections.chargeThreshold ρ Gyro.epsVac η (instantCost A κ ρ)))
  obtain ⟨big,bound⟩ := max_lt_iff.mp big
  refine ⟨d,big,w,?_⟩
  obtain ⟨_,_,_,_,_,sh,_,_,_,_,_,_,_,_,_,_,_,_,_,_,prot,_,f,
    σ,_,_,F,_,D,J,_,get⟩ := w
  obtain ⟨χ,_,_,runs⟩ := get.exists
  have law : ∀ᶠ Λ in atTop, Sections.Currents d κ ρ Gyro.epsVac Λ :=
    runs.mono fun _ h => h.2.2.1
  have x : PeakProtected d Gyro.epsVac width η γ :=
    NarrowStock.protect n pos sh pr pη bound prot law
  have l : AllWidths d Gyro.epsVac width η γ :=
    NarrowStock.all_widths n pos sh pr pη bound x f
  exact ⟨l,AllWidths.prescribed l Gyro.eps_pos⟩


end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
