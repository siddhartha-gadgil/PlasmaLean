/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftOffsets

/-! # Removing the angular corrector on complete histories -/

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

def shift (z : Book) : Space := (z last).2.1 - (z first).2.1

theorem interval_error (o : Cuts.Regular D) (q : Process D y i Q)
    {g : Kinetic.State → ℝ} (k : 0 ≤ K) (a : ∀ᵐ z ∂occupied D y i 0 10, |g z| ≤ K) :
    ∀ᵐ z ∂Q, |(∫ s in lived z, g (travel z s))| ≤ 10 * K := by
  have u := (q.occupation o).quasiMeasurePreserving.ae a
  rw [Process.exposure, ae_restrict_iff' Process.spanTime_meas] at u
  filter_upwards [Measure.ae_ae_of_ae_prod u, q.support] with z h hz
  have j := ae_restrict_of_ae_restrict_of_subset hz h
  have v : ∀ᵐ s ∂volume.restrict (lived z), ‖g (travel z s)‖ ≤ K := by
    filter_upwards [j, ae_restrict_mem (measurableSet_Ioc (a := (z first).1)
      (b := (z last).1))] with t m ht
    exact m (Ioc_subset_Icc_self ht)
  have : IsFiniteMeasure (volume.restrict (lived z)) := by
    unfold lived
    infer_instance
  rw [← Real.norm_eq_abs, mul_comm]
  refine (norm_integral_le_of_norm_le_const v).trans (mul_le_mul_of_nonneg_left ?_ k)
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  exact (measureReal_mono hz).trans_eq (by norm_num [Real.volume_real_Ioc])

theorem jump_value (q : Process D y i Q) {u : Jet Kinetic.State} (h : u ∈ tests y i) :
    ∀ᵐ z ∂Q, jump u z = u.1 (z last) - u.1 (z first) -
      ∫ s in lived z, u.2.1 (travel z s) := by
  filter_upwards [q.histories, q.support, (q.equation u h).2] with z p r l
  have f : travel z 0 = z first := by simpa only [instant_first] using p.2.1 first
  have b : travel z 10 = z last := by simpa only [instant_last] using p.2.1 last
  rw [jump, l.1, l.1]
  simp only [compensatedAt, clockZero, clockEnd, along, inter_eq_self_of_subset_right r,
    Ioc_self, empty_inter, setIntegral_empty, sub_zero, f, b]
  ring

theorem jump_error (o : Cuts.Regular D) (q : Process D y i Q)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P) (hm : 0 ≤ M) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M) (j : Fin 3) :
    ∀ᵐ z ∂Q, |coord j (shift z) - jump (tracer y i α α⁻¹ P j) z| ≤
      allowance i P M * α⁻¹ := by
  let u := tracer y i α α⁻¹ P j
  have b : ∀ᵐ z ∂occupied D y i 0 10, |u.2.1 z| ≤ driftPrice i P M * α⁻¹ := by
    filter_upwards [h, m] with z d l
    exact tracer_drift j a ha hp hm z d l
  filter_upwards [jump_value q (tracer_mem y i α (inv_pos.mpr ha) P j),
    interval_error o q (mul_nonneg (driftPrice_nonneg _ _ hm) (inv_pos.mpr ha).le) b]
    with z e c
  rw [shift, map_sub, e, allowance]
  have v := tracer_value y i ha hp j
  unfold u at c
  rw [abs_le] at c ⊢
  constructor <;> linarith only [c.1,c.2,(abs_le.mp (v (z first))).1,
    (abs_le.mp (v (z first))).2,(abs_le.mp (v (z last))).1,(abs_le.mp (v (z last))).2]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
