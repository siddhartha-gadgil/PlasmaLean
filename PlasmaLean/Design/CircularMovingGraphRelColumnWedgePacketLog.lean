/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketAction

/-! # Cutoff-independent control of corrected derivatives on each momentum fiber -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}

def fieldFiber (m ν : Fin 6 → Domain → ℝ) (i : Fin 6) (t : ℝ) (x p : Space) :=
  ‖grad (ν i) (t,x,p)‖ * m i (t,x,p)

namespace Family

variable (v : Family r α R)

def priceConstant (C : ℝ) (i : Fin 6) : ℝ :=
  if a : 0 < α i then |gradientConstant (v.setup i a).cut * C| else 0

theorem price_nonneg (C : ℝ) (i : Fin 6) : 0 ≤ v.priceConstant C i := by
  unfold priceConstant
  split <;> positivity

theorem field_fiber (w : Discrepancy T L C m) (l : L < R) {n : ℕ}
    (p : 0 < h) (q : h ≤ Cone.cutoff n)
    (i : Fin 6) {t : ℝ} (u : t ∈ Ioc 0 T) (x : Space) :
    Integrable (fieldFiber m (v.test n h) i t x) ∧
      (∫ y, fieldFiber m (v.test n h) i t x y) ≤ v.priceConstant C i * Cone.scale n := by
  by_cases a : 0 < α i
  · let s := v.setup i a
    let F := fun y : Space => ‖fderiv ℝ
      (fun z => s.zeta (Cone.cutoff n) h ((t,x 2),z)) y‖ * m i (t,x,y)
    have d : Measurable (fun y => m i (t,x,y)) :=
      (w.meas i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hm := s.grad_weighted p.le (q.trans (Cone.cutoff_le n)) (t,x 2)
      (Cone.cutoff_pos n) (Cone.cutoff_le n) w.size d (fun y => w.bound i (t,x,y) u)
    have e : (ball (0:Space) R).indicator F =ᵐ[volume] fieldFiber m (v.test n h) i t x := by
      filter_upwards [show ∀ᵐ y : Space, y ≠ 0 by simp [ae_iff]] with y y'
      by_cases z : y ∈ ball (0:Space) R
      · rw [indicator_of_mem z,fieldFiber,v.active n h a,grad_lift _ _ p _ y']
      · have d : m i (t,x,y) = 0 := by
          by_contra hc
          exact z (mem_ball_zero_iff.mpr ((w.support i _ u hc).2.trans_lt l))
        rw [indicator_of_notMem z,fieldFiber,d,mul_zero]
    refine ⟨((integrable_indicator_iff measurableSet_ball).mpr hm.1).congr e,?_⟩
    rw [← integral_congr_ae e,integral_indicator measurableSet_ball]
    have b : 1+log (1/Cone.cutoff n) = Cone.scale n := Cone.scale_eq n
    exact hm.2.trans (by
      rw [b]
      refine mul_le_mul_of_nonneg_right ?_ (Cone.scale_pos _).le
      simpa [priceConstant,a,s] using le_abs_self (gradientConstant s.cut * C))
  · have z : fieldFiber m (v.test n h) i t x = fun _ => 0 :=
      funext fun y => by rw [fieldFiber,(v.inactive_action a n h _).2,norm_zero,zero_mul]
    rw [z]
    exact ⟨integrable_zero _ _ _,by simp [priceConstant,a]⟩

end Family

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
