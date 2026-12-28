/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCommonComplete

/-! # Shared observer parameters across zone and scattering choices -/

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

open Rel.Kernel.Local.Reaction (commonParameters)

variable {C : ℝ} {pc : 0 ≤ C}

/-- The sensor, kinetic cutoff and support radius precede the reaction
constant and the two trajectories. Thresholds for accuracy and scale are
allowed to depend on the actual reaction and angular parameters. -/
def CommonReadings (dev : Device τ β) (ε width ξ γ : ℝ) (pc : 0 ≤ C)
    (P₀ N X A : ℝ) (common : KineticFamily dev.a pc P₀ N) : Prop :=
  ∃ R > 0, ∀ M₀ : ℝ, ∀ᶠ L : ℝ in atTop, P₀ < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    ∀ {c : ℝ} (x : Rel.Kernel.Zone dev.a c 1) (y : Rel.Kernel.Zone dev.a c 0.9),
    let P := commonParameters x.fit pc
    let s := Sensors.radial _ (common x y).radial F hi
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, α i ≤ M₀) →
    Sections.RateControl dev x y ε width ξ γ P P₀ R N P₀ L s α X ∧
    ∀ θ, Stability.Fits dev.v θ → ∀ minD e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop, dev.RateWitnesses x y ε θ width ξ γ α
        P P₀ R N P₀ L s Λ minD e b' z f η σ X A

theorem CommonReadings.boxes {common : KineticFamily dev.a pc P₀ N}
    (h : CommonReadings dev ε width ξ γ pc P₀ N X A common)
    (x : Rel.Kernel.Zone dev.a c 1) (y : Rel.Kernel.Zone dev.a c 0.9) :
    MeasuredBoxes dev x y ε width ξ γ (commonParameters x.fit pc) P₀ N P₀ X A
      (common x y).radial := by
  obtain ⟨R,p,r⟩ := h
  refine ⟨R,p,fun M₀ => ?_⟩
  filter_upwards [r M₀] with L q
  exact ⟨q.1,fun F fl hi => q.2 F fl hi x y⟩

theorem KineticFamily.observe (common : KineticFamily dev.a pc P₀ N)
    (full : CompleteWall dev.a pulsePermeability β dev.v dev.H)
    (jump : Jump dev.v dev.H dev.i dev.o dev.Ψ U₀)
    (current : Conduction.PlanarResponse.Opening.Protected dev ε width ξ γ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents dev κ ρ ε Λ)
    (he : 0 < ε) (pξ : 0 < ξ)
    (sh : PolarShape κ ρ dev.v dev.H) (pr : 0 < ρ)
    (high : ∀ {c : ℝ} (hc : c ∈ Icc (52000:ℝ) 52002),
      Sections.chargeThreshold ρ ε ξ (Sections.stripPrice κ ρ ε (commonParameters hc pc)
        N (physical (chargeUnit ε) P₀ P₀ X)) < dev.l)
    (work : ∀ {c : ℝ} (hc : c ∈ Icc (52000:ℝ) 52002), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      WorkLaw (chargeUnit ε) 10 (commonParameters hc pc) P₀ N P₀ (fun i s => α i/s^3)
        U₀ (Sheet.electricCost U₀ sheetConstant) X) :
    CommonReadings dev ε width ξ γ pc P₀ N X (physical (chargeUnit ε) P₀ P₀ X) common := by
  obtain ⟨D,⟨w⟩⟩ := Sections.universal_winding dev full jump
  obtain ⟨D₀,bd⟩ := SheetRun.trace_bound dev.wall
  have h₀ : (52000:ℝ) ∈ Icc (52000:ℝ) 52002 := by constructor <;> norm_num
  obtain ⟨x⟩ := dev.a.zone h₀ (N:=1) (by constructor <;> norm_num)
  obtain ⟨y⟩ := dev.a.zone h₀ (N:=0.9) (by constructor <;> norm_num)
  obtain ⟨R,hr,r⟩ := common.complete (full.1.2 x y (chargeUnit ε)) dev.wall w.bd w.mem w.cont w.far
  refine ⟨R,hr,?_⟩
  intro M₀
  let P := commonParameters h₀ pc
  filter_upwards [r M₀,eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ P₀ U₀),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D 10 P),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P)] with L run al dl enough
  refine ⟨run.1,?_⟩
  intro F fl hi c x y P s α pos ceil
  have j := common x y
  have peak := j.rates current law he pξ pos sh pr (high x.fit) run.1 fl hi w
    (work x.fit α pos) bd enough al dl hr
  refine ⟨peak,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  exact j.record fit he pos run.1 fl hi peak (run.2 F fl hi x y α pos ceil)
    minD pe pb pz pf pη

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
