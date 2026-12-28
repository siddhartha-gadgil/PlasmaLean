/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRecorded

/-! # End-to-end measurements for nonnegative inverse-cube coefficients -/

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

/-- The spatial radius can reflect the chosen geometry. The kinetic
radius A and work bound X cover all sufficiently large cutoffs, every
larger radial sensor, and every tolerance for the measurements. -/
def MeasuredRates (dev : Device τ β) (x : Rel.Kernel.Zone dev.a c 1)
    (y : Rel.Kernel.Zone dev.a c 0.9) (ε width ξ γ : ℝ) (α : Fin 6 → ℝ)
    (P : Parameters) (P₀ N Q X A : ℝ) (pN : 0 ≤ P.A+10*N) : Prop :=
  ∃ R > 0, ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
    Sections.RateControl dev x y ε width ξ γ P P₀ R N Q L
      (Sensors.radial _ pN F hi) α X ∧
    ∀ θ, Stability.Fits dev.v θ → ∀ minD e b' z f η : ℝ,
      0 < e → 0 < b' → 0 < z → 0 < f → 0 < η →
      ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop, dev.RateWitnesses x y ε θ width ξ γ α
        P P₀ R N Q L (Sensors.radial _ pN F hi) Λ minD e b' z f η σ X A

theorem Preset.recorded (j : Preset x y P P₀ N Q)
    (full : CompleteWall dev.a pulsePermeability β dev.v dev.H)
    (jump : Jump dev.v dev.H dev.i dev.o dev.Ψ U₀)
    (current : Conduction.PlanarResponse.Opening.Protected dev ε width ξ γ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents dev κ ρ ε Λ)
    (he : 0 < ε) (pξ : 0 < ξ) (pos : ∀ i, 0 ≤ α i)
    (sh : PolarShape κ ρ dev.v dev.H) (pr : 0 < ρ)
    (high : Sections.chargeThreshold ρ ε ξ
      (Sections.stripPrice κ ρ ε P N (physical (chargeUnit ε) P₀ Q X)) < dev.l)
    (work : WorkLaw (chargeUnit ε) 10 P P₀ N Q (fun i s => α i/s^3)
      U₀ (Sheet.electricCost U₀ sheetConstant) X) :
    MeasuredRates dev x y ε width ξ γ α P P₀ N Q X (physical (chargeUnit ε) P₀ Q X)
      j.radial := by
  obtain ⟨D,⟨w⟩⟩ := Sections.universal_winding dev full jump
  obtain ⟨D₀,bd⟩ := SheetRun.trace_bound dev.wall
  obtain ⟨R,hr,r⟩ := j.complete (full.1.2 x y (chargeUnit ε)) dev.wall w.bd w.mem w.cont w.far
  refine ⟨R,hr,?_⟩
  filter_upwards [r α pos,eventually_ge_atTop (cutoff (chargeUnit ε) P P₀ Q U₀),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D 10 P),
    eventually_ge_atTop (referenceCap (chargeUnit ε) P.A P₀ D₀ 10 P)] with L run al dl enough
  refine ⟨run.1,?_⟩
  intro F fl hi
  have peak := j.rates current law he pξ pos sh pr high run.1 fl hi w work bd enough al dl hr
  refine ⟨peak,?_⟩
  intro θ fit minD e b' z f η pe pb pz pf pη
  exact j.record fit he pos run.1 fl hi peak (run.2 F fl hi)
    minD pe pb pz pf pη

theorem MeasuredRates.charged {pN : 0 ≤ P.A+10*N}
    (h : MeasuredRates dev x y ε width ξ γ α P P₀ N Q X A pN)
    (active : ∀ i, i ≠ 5 → 0 < α i)
    (fit : Stability.Fits dev.v θ) (minD minL : ℝ) {e b' z f η : ℝ}
    (pe : 0 < e) (pb : 0 < b') (pz : 0 < z) (pf : 0 < f) (pη : 0 < η) :
    ∃ σ ∈ Ioc (0:ℝ) 0.001, ∀ᶠ Λ : ℝ in atTop,
      dev.SupportedWitnesses x y ε θ width ξ γ α Λ minD minL e b' z f η σ X A := by
  obtain ⟨_,_,q⟩ := h
  obtain ⟨L,⟨_,r⟩,gt⟩ := (q.and (eventually_gt_atTop minL)).exists
  obtain ⟨_,live⟩ := r _ (le_max_left L (Rel.Collision.A+7000)) (le_max_right ..)
  obtain ⟨σ,i,live⟩ := live _ fit minD e b' z f η pe pb pz pf pη
  exact ⟨σ,i,live.mono (fun _ h => (h.charged active).supported gt)⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
