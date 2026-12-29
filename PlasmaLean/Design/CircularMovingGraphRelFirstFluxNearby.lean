/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxInstant

/-! # Every fixed velocity stays in a common observation neighborhood for small times -/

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


theorem shift_inside {r : ℝ} (sub : tsupport g ⊆ D) (h : s ∈ Icc 0 T) (u : T*‖v‖ ≤ r) :
    tsupport (shift g T v s) ⊆ cthickening r (closure D) := by
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  have y : x + (T-s) • v ∈ D := sub (subset_tsupport _ hx)
  apply mem_cthickening_of_dist_le _ _ _ _ (subset_closure y)
  rw [dist_self_add_right,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ h.1) (norm_nonneg _)) u

theorem Probes.frame (a : Probes D) (v : Space) (duration : 0 < H)
    (op : IsOpen B) (sub : closure D ⊆ B) (w : B ⊆ W) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), T ∈ Ioc (0:ℝ) 1 ∧ ∃ f : Frame W T H (a.g T) v, f.B ⊆ B := by
  obtain ⟨r,hr,s⟩ := a.regular.bd.isCompact_closure.exists_cthickening_subset_open op sub
  have m : Tendsto (fun t : ℝ => t*‖v‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const ‖v‖) :
        Tendsto (fun t : ℝ => t*‖v‖) (𝓝[>] 0) (𝓝 (0*‖v‖)))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioc_mem_nhdsGT duration,
    m.eventually (eventually_lt_nhds hr)] with T h t u
  exact ⟨h,⟨_,a.regular.bd.isCompact_closure.cthickening,s.trans w,Ioc_subset_Icc_self t,
    a.smooth T h,a.compact T h,fun _ j => shift_inside (a.sub T h) j u.le⟩,s⟩

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
