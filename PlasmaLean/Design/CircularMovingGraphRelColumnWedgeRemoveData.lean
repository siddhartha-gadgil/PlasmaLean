/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemovePlanar

/-! # Physical weighted removal with the exact angular cancellation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {f : Domain → ℝ}

theorem compact_momentum {T M R : ℝ} {K : Set Space}
    (k : IsCompact K) (m : AEStronglyMeasurable f (region T K))
    (c : ∀ᵐ z ∂region T K, |f z| ≤ M)
    (v : ∀ᵐ z ∂region T K, R ≤ ‖z.2.2‖ → f z = 0) :
    Integrable f (region T K) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 k.measure_ne_top
  have i : Integrable ((ball (0:Space) R).indicator fun _ => M) :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (measure_ball_lt_top.ne))
  refine ((i.comp_snd (volume.restrict K)).comp_snd (volume.restrict (Ioc 0 T))).mono' m ?_
  filter_upwards [v,c] with z g h
  by_cases e : z.2.2 ∈ ball (0:Space) R
  · rw [indicator_of_mem e]
    exact h
  · rw [indicator_of_notMem e,g (by simpa [mem_ball] using e),norm_zero]

/-- Only the discrepancy needs the wedge support for the compensated
transport term. The source has no such localization hypothesis. -/
def Inside (T : ℝ) (K : Set Space) (R : ℝ) (m : Domain → ℝ) : Prop :=
  ∀ᵐ z ∂region T K, m z ≠ 0 → |z.2.1 2| < z.1 ∧ ‖z.2.2‖ < R

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b U : ℝ} {K : Set Space} (s : Setup r i α R)

theorem action_mass (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (i' : Integrable f (region T K)) (v : Inside T K R f) :
    Integrable (fun z => f z * action (planar r i) (diffusive (angle i)) (lift s ε h) z)
      (region T K) := by
  let C := |2*s.cut.bound| * (ε^2)⁻¹
  refine (i'.norm.mul_const C).mono'
    (i'.aestronglyMeasurable.mul (measurable_action s ε p K)) ?_
  filter_upwards [v,ae_time T K,ae_momentum T K] with z u t y
  rw [norm_mul]
  by_cases n : f z = 0
  · simp [n]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact (planar_m23 s a b p q z t (u n).1 y (u n).2.le).trans
    (mul_le_mul (le_abs_self _) (w_le a _) (Compensated.wp _ _) (abs_nonneg _))

theorem planar_data {g j : Domain → ℝ} {N : ℝ}
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε)
    (k : IsCompact K) (m : AEStronglyMeasurable f (region T K))
    (c : ∀ᵐ z ∂region T K, |f z| ≤ U) (v : Inside T K R f)
    (src : Integrable g (region T K))
    (mj : AEStronglyMeasurable j (region T K))
    (cj : ∀ᵐ z ∂region T K, |j z| ≤ N)
    (vj : ∀ᵐ z ∂region T K, R ≤ ‖z.2.2‖ → j z = 0) :
    Data T K (planar r i) (diffusive (angle i)) f g j (lift s ε h) := by
  have j' := weighted_error s a b p (q.trans b) k mj cj vj
  have i' : Integrable f (region T K) := by
    apply compact_momentum (R := R) k m c
    filter_upwards [v] with z y u
    exact by_contra fun w => (y w).2.not_ge u
  have i'' := action_mass s a b p q i' v
  have d := lift_smooth s ε p
  have x := ae_smooth T K d
  have x' := ae_of_all (region T K) (lift_bound s a p.le (q.trans b))
  have y : ∀ᵐ z ∂region T K, ‖(planar r i z).2‖ ≤ s.B :=
    (ae_time T K).mono fun z t => planar_bound s z t
  refine Data.bounded k (diffusive_commutes _) ?_
    (planar_measurable r i).snd.aestronglyMeasurable m mj x y c cj x'
    (stage_integrable i'' src x x' j')
  exact (ae_momentum T K).mono fun z u => (d z u).differentiableAt (by simp)

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
