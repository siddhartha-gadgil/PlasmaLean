/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReactionBound
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationTotal

/-! # Reduction of the six-species source estimate to daughter birth profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff
open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal


namespace Direct
open Change.Variation
theorem slot_sub {R B D H : ℝ} {Q J : Y → ℝ} (a : Slot R B Q) (b : Slot D H J) :
    Slot (max R D) (B+H) (Q-J) := by
  refine ⟨a.meas.sub b.meas,fun y =>
    (norm_sub_le _ _).trans (add_le_add (a.bound y) (b.bound y)),?_⟩
  intro y h
  rw [Pi.sub_apply,a.off _ ((le_max_left ..).trans_lt h),
    b.off _ ((le_max_right ..).trans_lt h),sub_zero]

theorem slot_split {R B D H η ε : ℝ} {Q J : Y → ℝ} {v : ℝ → ℝ}
    (a : Slot R B Q) (b : Slot D H J)
    (h : Variation.Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) :
    A η v Q ≤ A η v (Q-J) + A η v J := by
  have m := ((slot_sub a b).pair_formula h p q l (kernel_rectangle p)).1
  have n := (b.pair_formula h p q l (kernel_rectangle p)).1
  unfold A
  rw [← integral_add m n]
  apply integral_mono (a.pair_formula h p q l (kernel_rectangle p)).1 (m.add n)
  intro x
  unfold Variation.pair
  rw [Pi.add_apply,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h.base_nonneg _) (rectangle_nonneg p p _))
  have e : increment η Q x = increment η (Q-J) x + increment η J x := by
    simp only [increment,Pi.sub_apply]
    ring
  rw [e]
  exact abs_add_le _ _

theorem full_bound (d : Calibrated) (P : Parameters) (C L R D : ℝ) (pc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε B H : ℝ} {v : Fin 6 → ℝ → ℝ}
      {F Q J : Fin 6 → Y → ℝ} {U : ℝ → Cell},
      (∀ j, Variation.Weight ε (v j)) → 0 < η → η ≤ ε → ε ≤ 1 →
      Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      (∀ i, Slot R B (Q i)) → (∀ i, Slot D H (J i)) →
      (∀ i, ∀ᵐ z, ∀ᵐ x, Q i (z,x) = rawLaw d P (U z) (i,x)) →
      (∀ i, ∀ᵐ z, ∀ᵐ x, J i (z,x) = birth d P i (U z) x) →
      Variation.total η v Q ≤ K * (1 + Variation.total η v F) + Variation.total η v J := by
  choose K k b using source_bound d P C L (max R D) pc
  refine ⟨∑ i, K i,Finset.sum_nonneg (fun i _ => k i),?_⟩
  intro η ε B H v F Q J U h p q l f u a c e g
  unfold Variation.total
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  refine (slot_split (a i) (c i) (h i) p q l).trans (add_le_add
    (b i h p q l f u (slot_sub (a i) (c i)) ?_) le_rfl)
  filter_upwards [e i,g i] with z w r
  filter_upwards [w,r] with x j m
  rw [Pi.sub_apply,j,m,direct]

end Direct
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
