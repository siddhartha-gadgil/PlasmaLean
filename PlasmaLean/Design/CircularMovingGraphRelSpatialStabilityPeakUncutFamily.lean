/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakUncutSurveys

/-! # Simultaneous guarantees on any device with the common kinetic data -/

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

/-- One survey geometry works for all these estimates. Stability of
the phase, field and release, and the measured gains, are uniform
over singular angular laws at each fixed profile and solver threshold.
The survey tolerances may depend on the angular law. -/
theorem KineticFamily.guarantees (common : KineticFamily dev.a pc P₀ N) :
    ∃ (B : Set Space) (d D : ℝ),
      (∀ᶠ Λ in atTop, Nonempty (Survey dev.v dev.W B d D Λ)) ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone dev.a c 1) (y : Rel.Kernel.Zone dev.a c 0.9),
      let P := commonParameters x.fit pc
      ∀ L > P₀, ∀ ε : ℝ,
        Guaranteed dev.v dev.H x y (chargeUnit ε) P P₀ N P₀ L ∧
        ∀ rate, (∀ i, Measurable (rate i)) → Sample.Singular L rate →
        ∀ θ, Fits dev.v θ → ∀ K,
          Surveyed dev.v dev.H x y ε P P₀ N P₀ L rate dev.W B d D θ K dev.sharp := by
  obtain ⟨b,hb⟩ := dev.inhabited
  have inner : (core dev.v.R dev.v.z).Nonempty :=
    ⟨b,dev.pair.inside (subset_closure (dev.pair.nest (subset_closure hb)))⟩
  obtain ⟨_,cap⟩ := dev.cap
  obtain ⟨B,mb,inside,d,D,pd,_,survey⟩ := surveys dev.wall
  refine ⟨B,d,D,survey,?_⟩
  intro c x y P L ql ε
  have j := common x y
  exact ⟨j.uncut_accuracy dev.wall cap dev.field_continuous inner (chargeUnit ε) ql,
    fun _ h sg _ fit K => j.uncut_surveys dev.wall cap dev.field_continuous inner dev.sharp
      ql ε h sg fit mb inside pd D K⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
