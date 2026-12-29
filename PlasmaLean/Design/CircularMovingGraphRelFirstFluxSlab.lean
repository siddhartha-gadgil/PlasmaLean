/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxInterface

/-! # The first outward transfer for a moment concentrated near one velocity -/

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

variable {g : Space → ℝ} {v : Space} {r s t : ℝ}

variable {A U : Set Space} {b d : ℝ}

theorem Interface.sub (e : Interface W D A U) : D ⊆ W :=
  (subset_closure.trans e.outer).trans e.inside

/-- Sharp when a moment moves with a single velocity. For a cell of
velocities, K controls the variation about a chosen velocity v. -/
theorem Surface.slab (z : Surface D) (a : Probes D) (e : Interface W D A U)
    (p : Balance W H M ρ S J) (h : 0 < H) (q : Jump D A U ρ b d) (n : 0 ≤ K)
    (m : ∀ u ∈ Icc 0 H, ∀ᵐ x ∂volume.restrict W, ‖J u x - ρ u x • v‖ ≤ K) :
    Envelope (fun t => exported D ρ S t / t) (d*z.loss v) (4*a.C*K) := by
  let E := fun t : ℝ => 4*a.C*K + 4*a.C*(t*‖v‖)*M + M*(a.C*t^2) + 2*M*a.C*t
  have i : Tendsto E (𝓝[>] 0) (𝓝 (4*a.C*K)) := by
    have c : Continuous E := by unfold E; fun_prop
    have r : E 0 = 4*a.C*K := by unfold E; ring
    rw [← r]
    exact c.continuousWithinAt
  have j : Tendsto (fun t => |d*Surface.ballistic D (a.g t) t v - d*z.loss v|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self,abs_zero,Surface.ballistic] using
      (((z.translation a v).const_mul d).sub_const (d*z.loss v)).abs
  have k := i.add j
  rw [add_zero] at k
  refine ⟨_,k,?_⟩
  filter_upwards [a.frame v h e.op e.outer e.inside,a.coverCore v e.compact e.inner]
    with t l c
  obtain ⟨ht,f,y⟩ := l
  obtain ⟨o,u⟩ := p.density 0 ⟨le_rfl,p.duration⟩
  have r := a.instant ht f p e.sub n m
  rw [q.rate z.regular.op.measurableSet e.op.measurableSet f y c o
    (ae_restrict_of_ae_restrict_of_subset e.inside u)] at r
  exact (abs_sub_le _ _ _).trans (add_le_add r le_rfl)

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
