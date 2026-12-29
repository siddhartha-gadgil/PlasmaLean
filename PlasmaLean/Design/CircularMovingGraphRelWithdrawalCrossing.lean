/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalTrajectory

/-! # The controller and conversion totals cross exactly once -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Control

/-- One crossing strictly inside the specified time bracket with the
indicated sign on both sides throughout the positive-time pulse. -/
def Crosses (F : ℝ → ℝ) : Prop :=
  ∃ t ∈ Ioo (3:ℝ) 8, F t = 0 ∧
    (∀ s ∈ Ioo 0 t, 0 < F s) ∧ (∀ s ∈ Ioc t 10, F s < 0) ∧
    ∀ s ∈ Ioc 0 10, F s = 0 ↔ s = t

theorem crosses_of_fall {F : ℝ → ℝ} (ct : ContinuousOn F (Icc 0 10))
    (early : ∀ t ∈ Ioc (0:ℝ) 3, 0 < F t) (late : F 8 < 0)
    (fall : StrictAntiOn F (Icc 3 10)) : Crosses F := by
  have p := early 3 (by norm_num)
  have e : Icc (3:ℝ) 8 ⊆ Icc 0 10 := Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨t,h,z⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ) ≤ 8)
    (ct.mono e) (show (0:ℝ) ∈ Icc (F 8) (F 3) from ⟨late.le,p.le⟩)
  have l : 3 < t := lt_of_le_of_ne h.1 (fun a => (ne_of_gt p) (a.symm ▸ z))
  have r : t < 8 := lt_of_le_of_ne h.2 (fun a => (ne_of_lt late) (a ▸ z))
  have j : t ∈ Icc 3 10 := ⟨h.1,(e h).2⟩
  have before (s) (u : s ∈ Ioo 0 t) : 0 < F s := by
    rcases le_total s 3 with b|b
    · exact early s ⟨u.1,b⟩
    · exact z ▸ fall ⟨b,u.2.le.trans j.2⟩ j u.2
  have after (s) (u : s ∈ Ioc t 10) : F s < 0 :=
    z ▸ fall j ⟨j.1.trans u.1.le,u.2⟩ u.1
  refine ⟨t,⟨l,r⟩,z,before,after,fun s hs => ⟨fun a => ?_,fun w => w.symm ▸ z⟩⟩
  rcases lt_trichotomy s t with b|b|b
  · exact ((before s ⟨hs.1,b⟩).ne' a).elim
  · exact b
  · exact ((after s ⟨b,hs.2⟩).ne a).elim

end Control

namespace Kernel.Zone

variable {a : Preparation} {c N : ℝ} (z : Zone a c N)

theorem withdrawal_crossing : Control.Crosses z.control.excessHeat := by
  apply Control.crosses_of_fall z.control.continuous_excess
  · intro s h
    exact lt_trans (mul_pos (mul_pos (by norm_num) z.density_positive) h.1) (z.excess_early h)
  · exact lt_trans z.excess_eight (mul_neg_of_neg_of_pos (by norm_num) z.density_positive)
  · intro s i t j h
    exact sub_neg.mp ((z.excess_decay i j h.le).trans_lt
      (mul_neg_of_neg_of_pos (neg_neg_of_pos z.density_positive) (sub_pos.mpr h)))

end Kernel.Zone

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
