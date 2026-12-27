/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationPair

/-! # Every fixed direction is controlled by the averaged pair variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M : ℝ} {v : ℝ → ℝ} {F K : Y → ℝ}
local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

/-- A constant depending only on the shape of the reference kernel
and the comparability of the normal and momentum weights. -/
def slope := (1+factor) * 4^4 /
  (volume.real (ball (0:Y) 1) * (height ℝ * height Space))

theorem slope_pos : 0 < slope := by
  have b : 0 < volume.real (ball (0:Y) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have t := factor_pos
  have g := height_pos ℝ
  have j := height_pos Space
  unfold slope
  positivity

theorem A_nonneg (h : Weight ε v) (p : 0 < η) (F : Y → ℝ) : 0 ≤ A η v F :=
  integral_nonneg (pair_nonneg h (kernel_rectangle p) F)

namespace Slot

variable (f : Slot L M F) (h : Weight ε v) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
include f h p q l

theorem directional {s : Y} (d : ‖s‖ ≤ η) :
    modulus (base v) F s ≤ slope * η * A η v F := by
  let k := kernel_rectangle p
  have g := f.comparable h p q l
  have a := g.kernel_bound d (g.integrable_kernel k.int k.off) k.nonneg
    (mul_pos (height_pos ℝ) (height_pos Space)) (fun y hy =>
      (productKernel_plateau p (mem_ball_zero_iff.mp hy).le).symm.le)
  rw [A,(f.pair_formula h p q l k).2,mul_assoc,mul_div_cancel₀ _ p.ne']
  exact a

theorem directed {s : Y} (d : ‖s‖ ≤ η) :
    (∫ y : Y, beta y.1 * v ‖y.2‖ * |F (y+s) - F y|) ≤ slope * η * A η v F :=
  f.directional h p q l d

theorem kernel_estimate (k : KernelAt η K) {B : ℝ}
    (u : ∀ s, ‖s‖ ≤ η → modulus (base v) F s ≤ B) :
    (∫ x, pair η v F K x) ≤ (∫ s, K s) * B / η := by
  rw [(f.pair_formula h p q l k).2]
  apply div_le_div_of_nonneg_right _ p.le
  rw [← integral_mul_const]
  apply integral_mono ((f.comparable h p q l).integrable_kernel k.int k.off) (k.int.mul_const _)
  intro s
  rcases le_or_gt ‖s‖ η with d|d
  · exact mul_le_mul_of_nonneg_left (u s d) (k.nonneg s)
  simp only [k.off s d,zero_mul,le_refl]

theorem pair_bound (k : KernelAt η K) :
    (∫ x, pair η v F K x) ≤ (∫ s, K s) * (mass L * (M+M)) / η :=
  f.kernel_estimate h p q l k fun _ g =>
    (f.shift_int h (p.trans_le q) (g.trans (q.trans l))).2

theorem A_bound : A η v F ≤ mass L * (M+M) / η := by
  simpa only [A,rectangle_integral p p,one_mul] using f.pair_bound h p q l (kernel_rectangle p)

/-- Any nonnegative kernel with the same support radius is allowed.
Only its mass enters the constant. -/
theorem replace (k : KernelAt η K) :
    (∫ x, pair η v F K x) ≤ slope * (∫ s, K s) * A η v F := by
  refine (f.kernel_estimate h p q l k fun _ g => f.directional h p q l g).trans_eq ?_
  field_simp

end Slot

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
