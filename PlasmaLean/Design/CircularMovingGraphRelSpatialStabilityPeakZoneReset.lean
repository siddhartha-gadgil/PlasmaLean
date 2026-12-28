/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneSource

/-! # The signed reset rate is bounded by its intrinsic production -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
open Fields Set MeasureTheory Filter Topology Metric Mild Flight.Species RelFiber
open Kernel.Local.Reaction (place place_meas place_integral)
open scoped ENNReal NNReal



namespace Window
variable (w : Window) {m cap : ℝ} (h : Profile m cap) (i j : Fin 6)

theorem reset_upper (r : Rate (w.reset h i j) 1)
    (t : ℝ) {R : ℝ} (l : m + cap ≤ R) (u : Cell) (nf : j ∉ fuels) :
    ∀ᵐ y ∂μ, r.gain t u y - (r.max:ℝ) * u y ≤ r.J * ceiling h ∧
      (y.1 ∈ fuels ∨ y.2 ∉ closedBall (0:Space) R →
        r.gain t u y - (r.max:ℝ) * u y ≤ 0) := by
  let a := w.reset h i j
  filter_upwards [r.gain_ae t u,clip_box a.mp u] with y e b
  have k := a.birth_range y
  have s := r.bound t u
  have n : 0 ≤ a.take u y := mul_nonneg (a.mask_range y).1 b.1
  have upper : r.gain t u y - (r.max:ℝ) * u y ≤ r.val t u * a.count u * a.birth y := by
    rw [e,add_sub_cancel_left,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ n) s.1
  refine ⟨upper.trans (mul_le_mul (r.activated t u) k.2 k.1 r.jp),?_⟩
  intro hy
  have z : a.birth y = 0 := by
    change place j h.density y = 0
    rcases hy with q|q
    · simp [place,show y.1 ≠ j from fun e => nf (e ▸ q)]
    have d : h.density y.2 = 0 := by
      apply h.window.cutoff
      rw [mem_closedBall_zero_iff,not_le] at q
      have v : ‖y.2‖ ≤ √(m^2+‖y.2‖^2) :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
      change cap ≤ √(m^2+‖y.2‖^2) - m
      linarith
    simp [place,d]
  exact upper.trans_eq (by rw [z,mul_zero])

end Window
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Transfer
