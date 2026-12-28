/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakAllWidths

/-! # A fixed bound on both sheet currents throughout the unified family -/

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


namespace Stability.Peak

variable {τ b ε η γ width ρ U₀ : ℝ} {κ : ℝ≥0} {d : Device τ b}


theorem unified_of_readings (d : Device τ b)
    (full : CompleteWall d.a pulsePermeability b d.v d.H)
    (he : 0 < ε) (current : AllWidths d ε width η γ) :
    d.UnifiedSurveys ε width η γ := by
  have neutral : d.NeutralTransport := Device.NeutralRecords.transport (d:=d) (d.neutral_records full)
  intro θ₀ pos
  obtain ⟨θ,i,fit,live⟩ := neutral.all_surveys θ₀ pos
  exact ⟨θ,i,fit,fun {_} x y => (live x y _ he).unified he fit current⟩

/-- Both current sheets have one common jump bound, while the device
can meet arbitrarily high field and sharp measurement targets. -/
theorem priced_unified (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧
    ∀ ε η γ width : ℝ, 0 < ε → 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ AllWidths d ε width η γ ∧
      d.UnifiedSurveys ε width η γ := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,choose⟩ := priced_devices pt pb
  refine ⟨a,κ,ρ,U₀,pr,pu,?_⟩
  intro ε η γ width he pη pg pw M
  obtain ⟨B,c⟩ := large_readings pt κ pr he pη pg pw
  obtain ⟨d,ha,full,sh,j,high⟩ := choose (max M B)
  obtain ⟨big,hi⟩ := max_lt_iff.mp high
  exact ⟨d,big,ha,full,sh,j,d.ideal,c d sh hi,unified_of_readings d full he (c d sh hi)⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
