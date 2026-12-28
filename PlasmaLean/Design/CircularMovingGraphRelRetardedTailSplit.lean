/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailContinuous

/-! # Separating the momentum ranges in the averaged retarded estimates -/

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


variable {A L C B R : ℝ} {g : Total} {K : Space → ℝ} {a : Space} {Φ : Phase → ℝ}

theorem probe_weight (ck : Continuous K) (hk : HasCompactSupport K) (g : Total) (a : Space) :
    Integrable (fun z : Phase => |K (z.1-a)| * |g z|) ν := by
  obtain ⟨R,b⟩ := hk.exists_bound_of_continuous ck
  refine (((L1.integrable_coeFn g).abs).const_mul R).mono'
    (((ck.comp (continuous_fst.sub continuous_const)).abs.measurable.mul
      (continuous_abs.measurable.comp (Lp.stronglyMeasurable g).measurable)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,abs_abs]
  exact mul_le_mul_of_nonneg_right (b _) (abs_nonneg _)

/-- The volume factor depends only on the lower cutoff. -/
theorem split_cost (ck : Continuous K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (b : 0 ≤ B) (_r : 0 ≤ R)
    (bd : ∀ᵐ z ∂ν, ‖g z‖ ≤ C) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (low : ∀ z : Phase, z.2.2 ∈ closedBall 0 A → ‖Φ z‖ ≤ |K (z.1-a)| * B)
    (high : ∀ z : Phase, z.2.2 ∈ closedBall 0 L → ‖Φ z‖ ≤ |K (z.1-a)| * R) :
    (∫ z : Phase, ‖g z * Φ z‖ ∂ν) ≤
      Species.μ.real (allSlots A) * (|C| * B) + R * probe A g K a := by
  let E := (univ : Set Space) ×ˢ (allSlots A)ᶜ
  have me : MeasurableSet E := MeasurableSet.univ.prod (slots_meas A).compl
  have i : IntegrableOn (fun _ => |C| * B) (allSlots A) Species.μ :=
    integrableOn_const (allSlots_finite A)
  have ik : Integrable K := ck.integrable_of_hasCompactSupport hk
  have x := (ik.abs.comp_sub_right a).mul_prod
    (i.integrable_indicator (slots_meas A))
  have y := ((probe_weight ck hk g a).indicator me).const_mul R
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (x.add y) ?_).trans ?_
  · filter_upwards [bd,off] with z d l
    rw [norm_mul,Pi.add_apply]
    by_cases j : z.2.2 ∈ closedBall (0:Space) A
    · have k : z.2 ∈ allSlots A := ⟨mem_univ _,j⟩
      rw [indicator_of_mem k,indicator_of_notMem (show z ∉ E from fun t => t.2 k),
        mul_zero,add_zero]
      exact (mul_le_mul (d.trans (le_abs_self _)) (low z j) (norm_nonneg _) (abs_nonneg _)).trans
        (le_of_eq (by ring))
    have k : z.2 ∉ allSlots A := fun t => j t.2
    rw [indicator_of_notMem k,mul_zero,zero_add,
      indicator_of_mem (show z ∈ E from ⟨mem_univ _,k⟩)]
    by_cases m : z.2.2 ∈ closedBall (0:Space) L
    · rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (high z m) (abs_nonneg (g z))).trans
        (le_of_eq (by ring))
    simp [l m]
  rw [integral_add' x y,integral_const_mul,integral_indicator me,probe_eq ck hk]
  refine add_le_add_left ?_ _
  change (∫ z : Phase, |K (z.1-a)| * (allSlots A).indicator (fun _ => |C| * B) z.2
    ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |K (x-a)|),integral_sub_right_eq_self (fun x => |K x|),
    integral_indicator (slots_meas A),setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) nk

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
