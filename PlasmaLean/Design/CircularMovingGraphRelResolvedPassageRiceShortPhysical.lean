/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortUniform

/-! # One chart works at every physical dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

theorem sample_kinetic (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (f : Set.range X ⊆ protectedSI v W w Λ) (bd : frontier A ⊆ X '' angularCell)
    (o : protectedSI v W w Λ ⊆ D) (p : Kinetic.Dynamics D r.system i P)
    (u : Turns A) : Sample j x i P := by
  have z := good r h j.reg q p u
  refine ⟨z,fun _ m => prescribed j r h reg q f bd o p u m,?_⟩
  intro σ s g c
  have w := Tally.surface_trace j r h reg q f bd o p s c
  have e : Tally.marked A σ g =ᵐ[P] sum A σ g :=
    z.mono fun _ a => a.marked s fun _ _ => c.continuousAt
  exact Reads.of_flux c ⟨w.integrable.congr e,(integral_congr_ae e.symm).trans w.mean⟩

theorem sample_dilation (j : Chart A X) (u : Turns A)
    (bd : frontier A ⊆ X '' angularCell) (r : Measurement d)
    (h : d.Preserved y r.cells) (o : ObservationDomain v W w Λ U D)
    (q : expand Λ (closure A) ⊆ shieldInner v W w Λ)
    (f : Set.range X ⊆ κ.sheet) (k : expand Λ κ.Ω ⊆ shieldInner v W w Λ)
    (p : Kinetic.Dynamics D r.system i P) :
    Sample (j.scale (mul_pos light_pos d.length)) x i P := by
  let C := SI.light*Λ
  have a := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C a.ne'
  refine sample_kinetic _ r h o.regular ?_ ?_ ?_ o.inner p (u.scale a)
  · change closure (H '' A) ⊆ protectedSI v W w Λ
    rw [← H.image_closure]
    exact physical_region d.length q
  · rintro _ ⟨s,rfl⟩
    exact physical_region d.length k ⟨X s,(f (mem_range_self s)).1,rfl⟩
  change frontier (H '' A) ⊆ (C • X) '' angularCell
  rw [← H.image_frontier]
  rintro _ ⟨s,l,rfl⟩
  obtain ⟨y,b,rfl⟩ := bd l
  exact ⟨y,b,rfl⟩

theorem surface_edge (e : EmbeddedTorus R Z) :
    frontier (PhaseData.core R Z) ⊆ Forms.torusMap R Z '' angularCell := by
  obtain ⟨_,_,l⟩ := Flights.torus_square e.toPeriodicC2Torus
  rw [angularCell,← l]
  exact component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
