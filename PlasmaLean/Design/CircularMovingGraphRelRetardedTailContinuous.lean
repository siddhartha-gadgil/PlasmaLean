/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailProbe
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSourceUniform

/-! # Continuity of moving high momentum observations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tail

variable {K : Space → ℝ}

theorem probe_move (ck : Continuous K) (hk : HasCompactSupport K) (A : ℝ) (f : Total) :
    Continuous (probe A f K) := by
  obtain ⟨R,b⟩ := hk.exists_bound_of_continuous ck
  refine continuous_of_dominated (fun a => (probe_int ck hk A f a).aestronglyMeasurable) ?_
    ((mass_int A f).const_mul R) ?_
  · intro a
    filter_upwards with x
    rw [norm_mul,Real.norm_of_nonneg (mass_nonneg ..),Real.norm_eq_abs,abs_abs]
    exact mul_le_mul_of_nonneg_right (b _) (mass_nonneg ..)
  filter_upwards with x
  exact (ck.comp (continuous_const.sub continuous_id)).abs.mul continuous_const

theorem probe_difference (ck : Continuous K) (hk : HasCompactSupport K)
    {R : ℝ} (b : ∀ x, ‖K x‖ ≤ R) (A : ℝ) (f g : Total) (a : Space) :
    ‖probe A f K a - probe A g K a‖ ≤ R * ‖f-g‖ := by
  have pr := (norm_nonneg _).trans (b 0)
  rw [probe,probe,← integral_sub (probe_int ck hk _ _ _) (probe_int ck hk _ _ _)]
  refine (norm_integral_le_of_norm_le ((mass_int A (f-g)).const_mul R) ?_).trans ?_
  · filter_upwards [mass_change A f g] with x h
    rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
    exact mul_le_mul (b _) h (abs_nonneg _) pr
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (mass_le ..) pr

theorem probe_cont (ck : Continuous K) (hk : HasCompactSupport K) (A : ℝ) :
    Continuous (fun z : Total × Space => probe A z.1 K z.2) := by
  obtain ⟨R,b⟩ := hk.exists_bound_of_continuous ck
  rw [continuous_iff_continuousAt]
  intro z
  have t := (tendsto_iff_norm_sub_tendsto_zero.mp
    (continuous_fst.tendsto z)).const_mul R
  rw [mul_zero] at t
  have j : Tendsto (fun y : Total × Space => probe A y.1 K y.2 - probe A z.1 K y.2)
      (𝓝 z) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => probe_difference ck hk b _ _ _ _) t
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using! j.add
    (((probe_move ck hk A z.1).comp continuous_snd).tendsto z)

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
