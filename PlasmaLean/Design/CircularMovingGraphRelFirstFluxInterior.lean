/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxEnvelope

/-! # Translated interior tests coincide on every compact interior region -/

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


theorem Probes.fixedCore (a : Probes D) (v : Space) (k : IsCompact B) (s : B ⊆ D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ B, a.g t (x + t • v) = 1 := by
  obtain ⟨r,hr,z⟩ := k.exists_cthickening_subset_open a.regular.op s
  have m : Tendsto (fun t : ℝ => t^2 + t*‖v‖) (𝓝[>] 0) (𝓝 0) := by
    have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul,zero_pow (by norm_num : 2 ≠ 0),zero_add] using
      (l.pow 2).add (l.mul_const ‖v‖)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,m.eventually (eventually_lt_nhds hr)] with t h u
  intro x hx
  have c : ball (x + t • v) (t^2) ⊆ D := by
    intro y hy
    apply z
    apply mem_cthickening_of_dist_le _ _ _ _ hx
    refine le_trans (dist_triangle _ (x + t • v) _) ?_
    rw [dist_self_add_left,norm_smul,Real.norm_of_nonneg h.1.le]
    exact le_trans (add_le_add_left (mem_ball.mp hy).le _) u.le
  apply a.core _ h _ (c (mem_ball_self (pow_pos h.1 _)))
  intro n
  obtain ⟨y,e,i⟩ := mem_thickening_iff.mp n
  rw [a.regular.op.frontier_eq] at e
  exact e.2 (c (mem_ball.mpr ((dist_comm _ _).trans_lt i)))

theorem Probes.coverCore {A : Set Space} (a : Probes D) (v : Space)
    (k : IsCompact (closure A)) (s : closure A ⊆ D) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), EqOn (a.g t) (shift (a.g t) t v 0) A := by
  filter_upwards [a.fixedCore 0 k s,a.fixedCore v k s] with t e i
  intro x hx
  simpa only [smul_zero,add_zero,shift,sub_zero] using
    (e x (subset_closure hx)).trans (i x (subset_closure hx)).symm

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
