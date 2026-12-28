/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakBoxLaunch

/-! # Metering an entire coefficient box with one radial sensor -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays


open Pulse SheetRun Cuts PhaseData Contract Rel.Transfer
open Conduction Conduction.PlanarResponse.Opening MeteredRun

namespace Stability.Peak

variable {τ β c ε θ γ width ξ : ℝ}
    {dev : Device τ β} {x : Rel.Kernel.Zone dev.a c 1} {y : Rel.Kernel.Zone dev.a c 0.9}


open Spatial
open Column.Change.Kato

variable {P : Parameters} {P₀ R N Q L F U₀ X A : ℝ} {α : Fin 6 → ℝ}


open ConeGeometry

variable {κ : ℝ≥0} {ρ : ℝ}

/-- The spatial radius is common to all rates. Given any upper bound
for those rates, all sufficiently large auxiliary cutoffs and every larger
radial sensor serve the entire box. The allowed perturbation and the scale
threshold can still depend on the individual coefficients. -/
def MeasuredBoxes (dev : Device τ β) (x : Rel.Kernel.Zone dev.a c 1)
    (y : Rel.Kernel.Zone dev.a c 0.9) (ε width ξ γ : ℝ)
    (P : Parameters) (P₀ N Q X A : ℝ) (pN : 0 ≤ P.A+10*N) : Prop :=
  ∃ R > 0, ∀ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    Sections.RateControl dev x y ε width ξ γ P P₀ R N Q L
      (Sensors.radial _ pN F hi) α X ∧
    ∀ θ, Stability.Fits dev.v θ → ∀ minD e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop, dev.RateWitnesses x y ε θ width ξ γ α
        P P₀ R N Q L (Sensors.radial _ pN F hi) Λ minD e b' z f η σ X A

theorem Preset.boxes (j : Preset x y P P₀ N Q)
    (full : CompleteWall dev.a pulsePermeability β dev.v dev.H)
    (jump : Jump dev.v dev.H dev.i dev.o dev.Ψ U₀)
    (current : Conduction.PlanarResponse.Opening.Protected dev ε width ξ γ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents dev κ ρ ε Λ)
    (he : 0 < ε) (pξ : 0 < ξ)
    (sh : PolarShape κ ρ dev.v dev.H) (pr : 0 < ρ)
    (high : Sections.chargeThreshold ρ ε ξ
      (Sections.stripPrice κ ρ ε P N (physical (chargeUnit ε) P₀ Q X)) < dev.l)
    (work : ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
      U₀ (Sheet.electricCost U₀ sheetConstant) X) :
    MeasuredBoxes dev x y ε width ξ γ P P₀ N Q X (physical (chargeUnit ε) P₀ Q X)
      j.radial := by
  obtain ⟨D,⟨w⟩⟩ := Sections.universal_winding dev full jump
  obtain ⟨D₀,bd⟩ := SheetRun.trace_bound dev.wall
  obtain ⟨R,hr,r⟩ := j.box_complete (full.1.2 x y (chargeUnit ε)) dev.wall w.bd w.mem w.cont w.far
  refine ⟨R,hr,?_⟩
  intro M₀
  filter_upwards [r M₀,eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ Q U₀),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D 10 P),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P)] with L run al dl enough
  refine ⟨run.1,?_⟩
  intro F fl hi α pos ceil
  have peak := j.rates current law he pξ pos sh pr high run.1 fl hi w (work α pos) bd enough al dl hr
  refine ⟨peak,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  exact j.record fit he pos run.1 fl hi peak (run.2 F fl hi α pos ceil)
    minD pe pb pz pf pη

theorem MeasuredBoxes.rates {pN : 0 ≤ P.A+10*N}
    (h : MeasuredBoxes dev x y ε width ξ γ P P₀ N Q X A pN) (α : Fin 6 → ℝ)
    (pos : ∀ i, 0 ≤ α i) : MeasuredRates dev x y ε width ξ γ α P P₀ N Q X A pN := by
  obtain ⟨R,hr,k⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [k ‖α‖] with L l
  exact ⟨l.1,fun F fl hi => l.2 F fl hi α pos
    (fun i => (le_abs_self _).trans (norm_le_pi_norm α i))⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
