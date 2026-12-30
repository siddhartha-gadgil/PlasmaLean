/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMajorant

/-! # Price an integrable angular correction against the measured phase density -/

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

namespace Tilt

open RelJump

open Tail

variable {A L C U V₀ B R : ℝ} {g : Total} {K : Space → ℝ} {d : Space → ℝ}
    {a : Space} {Φ : Phase → ℝ}

theorem Majorant.split (j : Majorant A U V₀ d)
    (ck : Continuous K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (bd : ∀ᵐ z ∂ν, ‖g z‖ ≤ C) (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (test : ∀ z : Phase, z.2.2 ≠ 0 → ‖z.2.2‖ ≤ L → ‖Φ z‖ ≤ |K (z.1-a)| * d z.2.2) :
    (∫ z : Phase, ‖g z * Φ z‖ ∂ν) ≤ 6 * |C| * U + V₀ * probe A g K a := by
  let E := (univ : Set Space) ×ˢ (allSlots A)ᶜ
  have me : MeasurableSet E := MeasurableSet.univ.prod (slots_meas A).compl
  obtain ⟨F,i,price,b⟩ := j.slots C
  have ik : Integrable K := ck.integrable_of_hasCompactSupport hk
  have x := (ik.abs.comp_sub_right a).mul_prod i
  have y := ((probe_weight ck hk g a).indicator me).const_mul V₀
  have np : ∀ᵐ z ∂ν, z.2.2 ≠ 0 := by
    have a : ∀ᵐ x : Space ∂volume, x ≠ 0 := by simp [ae_iff]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae a)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (x.add y) ?_).trans ?_
  · filter_upwards [bd,off,np] with z c l p
    rw [norm_mul,Pi.add_apply]
    have pos := mul_nonneg (abs_nonneg (K (z.1-a))) (b z.2).1
    have n := mul_nonneg j.nonneg (indicator_nonneg (s:=E)
      (f:=fun z : Phase => |K (z.1-a)| * |g z|) (fun _ _ => by positivity) z)
    by_cases h : z.2.2 ∈ closedBall (0:Space) L
    · have u := test z p (mem_closedBall_zero_iff.mp h)
      by_cases m : ‖z.2.2‖ ≤ A
      · apply le_add_of_le_of_nonneg _ n
        rw [(b z.2).2 m]
        exact (mul_le_mul (c.trans (le_abs_self _)) u (norm_nonneg _) (abs_nonneg _)).trans_eq
          (by ring)
      apply le_add_of_nonneg_of_le pos
      have k : z.2 ∉ allSlots A := fun t => m (mem_closedBall_zero_iff.mp t.2)
      rw [indicator_of_mem (show z ∈ E from ⟨mem_univ _,k⟩),Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left
        (j.high _ (lt_of_not_ge m)) (abs_nonneg _))) (abs_nonneg _)).trans_eq (by ring)
    rw [l h,norm_zero,zero_mul]
    exact add_nonneg pos n
  rw [integral_add' x y,integral_const_mul,integral_indicator me,probe_eq ck hk]
  refine add_le_add_left ?_ _
  rw [integral_prod_mul (fun x => |K (x-a)|),integral_sub_right_eq_self (fun x => |K x|)]
  exact (mul_le_of_le_one_left (integral_nonneg fun z => (b z).1) nk).trans price


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
