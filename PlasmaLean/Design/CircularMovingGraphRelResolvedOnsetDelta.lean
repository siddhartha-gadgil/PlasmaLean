/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetSample

/-! # Short-time L² estimates on the electric and magnetic forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset

variable (d : BalancedPulse b W S w Λ L F hi rate)
open Average

theorem field_square (P : Fiber →L[ℝ] Space) {g : Space → Space} (R : ℝ)
    (j : ∀ᵐ a, P (A a) = g a) :
    (∫ a in ball (0:Space) R, ‖g a‖^2) ≤ ‖P‖^2 * ‖localization 0 R A‖^2 := by
  rw [local_norm,ballEnergy,← integral_const_mul]
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).mp (Lp.memLp A)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (i.integrableOn.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae j] with a h
  rw [← h,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2

theorem delta_time (R : ℝ) (n : ℕ) (p : 1 ≤ (d.evolution.run n).time)
    (sm : d.evolution.ε n ≤ 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖localization 0 R (delta d n t)‖ ≤ t * launchRate d (R+1) +
      ‖(d.evolution.k n).blend (initialTotal d) - initialTotal d‖ := by
  apply (blend_time (d.evolution.unit n) sm R).trans
  apply add_le_add_left
  rw [initialTotal,add_sub_add_right_eq_sub]
  exact field_time d _ n p ht

theorem delta_limit (R : ℝ) {η : ℝ} (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) τ,
      ‖localization 0 R (delta d n t)‖ ≤ η := by
  have l := MaxwellGroup.Kernel.blend_tendsto d.evolution.unit d.evolution.thin
    (tendsto_const_nhds (x:=initialTotal d))
  have c : Continuous (fun t : ℝ => t * launchRate d (R+1)) := by fun_prop
  have u : ∀ᶠ t : ℝ in 𝓝 0, t * launchRate d (R+1) < η/2 :=
    c.continuousAt.eventually (gt_mem_nhds (by simp [p]))
  obtain ⟨δ,q,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (u.filter_mono nhdsWithin_le_nhds)
  have a : 0 < δ := q
  refine ⟨min δ 1,⟨lt_min a zero_lt_one,min_le_right ..⟩,?_⟩
  filter_upwards [l.eventually (ball_mem_nhds _ (half_pos p)),
    d.evolution.reach 1 (by norm_num),d.evolution.thin.eventually (gt_mem_nhds zero_lt_one)]
    with n b j k t ht
  rw [dist_eq_norm] at b
  have w : t * launchRate d (R+1) < η/2 := by
    rcases ht.1.eq_or_lt with r|r
    · rw [← r,zero_mul]; exact half_pos p
    exact h ⟨r,ht.2.trans (min_le_left _ _)⟩
  exact (delta_time d R n j k.le (Icc_subset_Icc_right (min_le_right _ _) ht)).trans
    ((add_le_add w.le b.le).trans_eq (add_halves η))

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
