/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchoredGrid
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDevice

/-! # The marked magnetic cells are exact cuts of the physical pulse plan -/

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

namespace Device
variable {τ b c : ℝ} (d : Device τ b)

/-- Both marked cells are regular. Nonemptiness is inherited from the
confinement construction. -/
theorem markers : Markers (core d.pair.R d.pair.z) (core d.pair.S d.pair.w)
    (core d.v.R d.v.z) := by
  obtain ⟨_,_,_,_,_,_,_,x,y⟩ := d.confinement
  exact ⟨regular_core d.pair.one.emb x.compact,regular_core d.pair.two.emb y.compact,
    d.inhabited,d.pair.nest,d.pair.inside⟩

/-- The exact SI images of both marked cells are simultaneous cuts on
the same observation plan as both pressure faces. The choice of cells
and the core buffer precedes the SI bound and the measurement data. -/
theorem anchored_plans (x : Zone d.a c 1) (y : Zone d.a c 0.9) :
    ∃ B, Regular B ∧ closure B ⊆ core d.v.R d.v.z ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      ∀ C : ℝ, ∀ᶠ Λ : ℝ in atTop,
        ∃ p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ,
          Anchors ((fun z : Space => (SI.light*Λ) • z) '' core d.pair.R d.pair.z)
            ((fun z : Space => (SI.light*Λ) • z) '' core d.pair.S d.pair.w)
            (Dilation.back (SI.light*Λ) ⁻¹' core d.v.R d.v.z) p.E p.U := by
  have i := regular_core d.v.dom.inner d.v.dom.ci
  have o := regular_core d.v.dom.outer d.v.dom.co
  have q := i.growth o ⟨_,d.wall.pressure.2.1⟩ d.v.nested
  exact d.markers.plans d.sharp x y i o d.v.dom.nested q.2 d.wall.wall.op d.wall.gap

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
