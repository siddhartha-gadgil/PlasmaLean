/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxProbe

/-! # Interior and exterior values of the probe on a transverse ray -/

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

open CoilControl.SmoothBoundary CurvedFace CoilControl.Newton Sheet
open MaxwellGroup.Kirchhoff Fields.QSRank
open scoped Interval

variable {D : Set Space} {t : ℝ}

variable {x v : Space}

/-- Transversality places a ball of radius t² entirely on one side. -/
theorem ray_ball {S : Set Space}
    (a : ∀ᶠ z in Prompt.cone v, x + z.1 • z.2 ∈ S) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ball (x + t • v) (t^2) ⊆ S := by
  obtain ⟨T,e,F,w,q⟩ := mem_prod_iff.mp a
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp w
  filter_upwards [e,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pr)] with t ht p b
  intro y hy
  rw [mem_ball,dist_comm,dist_eq_norm] at hy
  have k := Prompt.ray_near _ rfl (show 0 < t from p) b hy
  exact k.2 ▸ (q (a:=(t,_)) ⟨ht,sub (mem_ball.mpr k.1)⟩ :
    x + t • (v - t⁻¹ • (x+t • v-y)) ∈ S)

theorem Probes.inside (a : Probes D)
    (h : ∀ᶠ z in Prompt.cone v, x + z.1 • z.2 ∈ D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a.g t (x + t • v) = 1 := by
  filter_upwards [ray_ball h,Prompt.short_time] with t k p
  apply a.core _ p _ (k (mem_ball_self (pow_pos p.1 _)))
  intro n
  obtain ⟨y,r,s⟩ := mem_thickening_iff.mp n
  rw [a.regular.op.frontier_eq] at r
  exact r.2 (k (mem_ball.mpr ((dist_comm _ _).trans_lt s)))

theorem Probes.outside (a : Probes D)
    (h : ∀ᶠ z in Prompt.cone v, x + z.1 • z.2 ∉ closure D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a.g t (x + t • v) = 0 := by
  have b : Tendsto (fun t : ℝ => (t,v)) (𝓝[>] 0) (Prompt.cone v) :=
    tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [b.eventually h,Prompt.short_time] with t k p
  exact image_eq_zero_of_notMem_tsupport (fun m => k (subset_closure (a.sub _ p m)))

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
