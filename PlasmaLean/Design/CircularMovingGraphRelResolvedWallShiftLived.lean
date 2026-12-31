/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftYoung

/-! # Recovering integrated displacement on the observed law -/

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

variable {η : ℝ}

theorem shift_le (q : Process D y i Q) :
    ∀ᵐ z ∂Q, ‖shift z‖ ≤ SI.light * 10 := by
  filter_upwards [q.histories] with z p
  have a : (0:ℝ) ∈ I := clockZero.property
  have b : (10:ℝ) ∈ I := clockEnd.property
  have h := p.2.2.2.2.2.2.1 0 a 10 b (by norm_num)
  have f : travel z 0 = z first := by simpa only [instant_first] using p.2.1 first
  have e : travel z 10 = z last := by simpa only [instant_last] using p.2.1 last
  rw [shift, ← f, ← e]
  refine h.1.2.trans (mul_le_mul_of_nonneg_left ?_ light_pos.le)
  exact (sub_le_self _ (p.2.2.2.2.2.1 _ a).1.1).trans (p.2.2.2.2.2.1 _ b).1.2

theorem shift_meas : Measurable shift :=
  (measurable_pi_apply last).snd.fst.sub (measurable_pi_apply first).snd.fst

theorem shift_int (q : Process D y i Q) : Integrable (fun z => ‖shift z‖ ^ 2) Q := by
  have := q.finite
  refine Integrable.of_bound (shift_meas.norm.pow_const 2).aestronglyMeasurable
    ((SI.light * 10) ^ 2) ?_
  filter_upwards [shift_le q] with z h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  gcongr

theorem shift_cost (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (a : Rate y i α) (ha : 0 < α) (hp : 0 < P) (hm : 0 ≤ M) (h : Support D y i P)
    (m : ∀ᵐ z ∂occupied D y i 0 10, ‖lorentz y i z‖ ≤ M)
    (u : 0 < η) (l : η ≤ 1) (w : α⁻¹ ≤ η ^ 2) :
    |α * ((∫ z, ‖shift z‖ ^ 2 ∂Q) - ∫ z, jumpTrace y i α α⁻¹ P z ∂Q)| ≤
      η * (α * (∫ z, jumpTrace y i α α⁻¹ P z ∂Q) + Q.real univ * (6 * allowance i P M ^ 2)) := by
  have := q.finite
  have b := shift_int q.toProcess
  have c := jumpTrace_int q α (inv_pos.mpr ha) P
  have f := (b.sub c).const_mul α
  have g := ((c.const_mul α).add (integrable_const (6 * allowance i P M ^ 2))).const_mul η
  rw [← integral_sub b c, ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae f.norm g ?_).trans_eq ?_)
  · filter_upwards [ae_all_iff.mpr (jump_error o q.toProcess a ha hp hm h m)] with z e
    exact square_vector u l ha w e
  rw [integral_const_mul, integral_add' (c.const_mul α) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul]

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
