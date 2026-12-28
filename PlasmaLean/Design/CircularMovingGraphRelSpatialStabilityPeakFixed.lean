/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRuns

/-! # Prescribing the momentum support throughout the device family -/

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


/-- A single set of kinetic bounds for each pair of zones and each
choice of scales and collision rates. They apply to every matching
device, independently of the current and resolution requirements. -/
def CommonSupport (a : Preparation) (U₀ : ℝ) : Prop :=
  ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9),
    ∃ (P : Parameters) (P₀ N Q : ℝ), ∃ h : Preset x y P P₀ N Q,
    ∀ ε > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 < α i) →
    ∃ X ≥ 0, ∃ A > 0, A = physical (chargeUnit ε) P₀ Q X ∧
    ∀ {τ b : ℝ} (d : Device τ b) (ha : d.a = a),
      CompleteWall d.a pulsePermeability b d.v d.H → Jump d.v d.H d.i d.o d.Ψ U₀ →
    ∀ {width η γ : ℝ}, AllWidths d ε width η γ →
      let x' : Zone d.a c 1 := ha.symm ▸ x
      let y' : Zone d.a c 0.9 := ha.symm ▸ y
      Reacting x' y' pulsePermeability d.v d.H ∧ LaunchJumps x' y' ε d.v d.H ∧
      Measured d x' y' ε width η γ α P P₀ N Q X A h.radial

theorem common_support (a : Preparation) (pu : 0 ≤ U₀) : CommonSupport a U₀ := by
  intro c x y
  obtain ⟨P,P₀,N,Q,h⟩ := preset x y
  refine ⟨P,P₀,N,Q,h,?_⟩
  intro ε he α active
  obtain ⟨X,px,work⟩ := Sections.price ε (fun i => (active i).le) h.hq h.hQ h.hn pu
  refine ⟨X,px,physical (chargeUnit ε) P₀ Q X,?_,rfl,?_⟩
  · have hp := h.launch
    unfold Stability.Peak.physical
    positivity
  intro τ b d ha full jump width η γ read
  subst a
  obtain ⟨r,_,q⟩ := d.trials x y
  exact ⟨r,(q ε he).1,h.measured full jump read he active work⟩

end Stability.Peak

open Stability.Peak

/-- Choose either the kinetic bounds or the device first. Their shared
data are the preparation and the common sheet-current bound. In particular
neither the momentum radius nor the work bound depends on winding
amplitude, dilation, sensor radius, launch tolerance or stopping cutoff. -/
theorem ten_second_common_support (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ (a : Preparation) (κ : ℝ≥0) (ρ U₀ : ℝ), 0 < ρ ∧ 0 ≤ U₀ ∧ CommonSupport a U₀ ∧
    ∀ ε η γ width : ℝ, 0 < ε → 0 < η → 0 < γ → 0 < width →
    ∀ M : ℝ, ∃ d : Device τ b, M < d.l ∧ d.a = a ∧
      CompleteWall d.a pulsePermeability b d.v d.H ∧ PolarShape κ ρ d.v d.H ∧
      Jump d.v d.H d.i d.o d.Ψ U₀ ∧ d.Ideal ∧ AllWidths d ε width η γ ∧
      d.UnifiedSurveys ε width η γ := by
  obtain ⟨a,κ,ρ,U₀,pr,pu,choose⟩ := priced_unified pt pb
  exact ⟨a,κ,ρ,U₀,pr,pu,common_support a pu,choose⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
