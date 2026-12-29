/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxScaledGauss

/-! # Both physical cuts have disjoint launch collars -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
variable {k : ℝ}
variable {τ β : ℝ} (d : Device τ β)

abbrev firstBody (k : ℝ) := region k (core d.v.R d.v.z)
abbrev secondBody (k : ℝ) := region k (core d.v.S d.v.w)
abbrev vessel (k : ℝ) := region k d.W

theorem nesting : closure (core d.v.R d.v.z) ⊆ core d.v.S d.v.w := by
  rw [← d.wall.inner,← d.wall.outer,← d.Ψ.image_closure]
  exact image_mono d.wall.ref.nest

theorem first_inside (p : 0 < k) : closure (firstBody d k) ⊆ secondBody d k := by
  change closure (Dilation.back k ⁻¹' _) ⊆ _
  rw [Cuts.closure_scale p]
  exact preimage_mono (nesting d)

theorem second_inside (p : 0 < k) : closure (secondBody d k) ⊆ vessel d k := by
  change closure (Dilation.back k ⁻¹' _) ⊆ _
  rw [Cuts.closure_scale p]
  exact preimage_mono d.wall.gap

theorem first_interface (p : 0 < k) :
    Interface (vessel d k) (firstBody d k) ∅ (secondBody d k) := by
  refine ⟨by simp,by simp,?_,first_inside d p,subset_closure.trans (second_inside d p)⟩
  exact d.v.dom.oo.preimage (by unfold back; fun_prop : Continuous (back k))

theorem second_interface (p : 0 < k) :
    Interface (vessel d k) (secondBody d k) (firstBody d k) (vessel d k) := by
  refine ⟨?_,first_inside d p,d.wall.wall.op.preimage
    (by unfold back; fun_prop : Continuous (back k)),second_inside d p,Subset.refl _⟩
  change IsCompact (closure (Dilation.back k ⁻¹' _))
  rw [Cuts.closure_scale p,← Dilation.scaled_region p]
  exact d.v.dom.ci.image (by fun_prop)

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
