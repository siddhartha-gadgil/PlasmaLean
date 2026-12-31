/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchCredit

/-! # Propagate the normal test along the active segment of a history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

variable {H : Set Book} {a b c : ℝ} {g : Kinetic.State → ℝ}
    {Z : Book}

theorem occupied_history {k : Kinetic.State → Prop}
    (o : Cuts.Regular D) (q : Process D y i Q)
    (h : ∀ᵐ z ∂occupied D y i 0 10, k z) :
    ∀ᵐ z ∂Q, ∀ᵐ t ∂volume.restrict (lived z), k (travel z t) := by
  have l := (q.occupation o).quasiMeasurePreserving.ae h
  rw [Process.exposure, ae_restrict_iff' Process.spanTime_meas] at l
  filter_upwards [Measure.ae_ae_of_ae_prod l,q.support] with z w hz
  have j := ae_restrict_of_ae_restrict_of_subset hz w
  filter_upwards [j, ae_restrict_mem (measurableSet_Ioc (a := (z first).1)
    (b := (z last).1))] with t m ht
  exact m (Ioc_subset_Icc_self ht)

def seen (U : Set Space) (z : Book) := ∃ t ∈ I, (travel z t).2.1 ∈ U

theorem passage_le (q : Process D y i Q) (U : Set Space) (H : Set Book) :
    ∀ᵐ z ∂Q, (seen U z → z ∈ H) → passage U z ≤ 12 * flag H z := by
  filter_upwards [q.histories,q.support] with z f e
  intro g
  have point (t : ℝ) (h : t ∈ I) : flag U (travel z t).2.1 ≤ flag H z :=
    mark_le fun j => g ⟨t,h,j⟩
  have p := point (instant first) first.property
  have r := point (instant last) last.property
  rw [f.2.1] at p r
  have w : span (flag (site U)) z ≤ 10 * flag H z := by
    have : IsFiniteMeasure (volume.restrict (lived z)) := by unfold lived; infer_instance
    have v : ∀ᵐ t ∂volume.restrict (lived z), ‖flag (site U) (travel z t)‖ ≤ flag H z := by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioc (a := (z first).1) (b := (z last).1))] with t m
      rw [Real.norm_of_nonneg (flag_nonneg ..),site_flag]
      exact point t (Ioc_subset_Icc_self (e m))
    refine le_trans (le_abs_self _) ?_
    rw [span,← Real.norm_eq_abs,mul_comm]
    refine (norm_integral_le_of_norm_le_const v).trans
      (mul_le_mul_of_nonneg_left ?_ (flag_nonneg ..))
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    exact (measureReal_mono e).trans_eq (by norm_num [Real.volume_real_Ioc])
  rw [passage, stamp_flag,stamp_flag]
  linarith only [p,r,w]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
