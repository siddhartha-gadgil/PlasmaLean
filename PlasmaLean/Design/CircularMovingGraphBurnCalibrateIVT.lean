/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateLaw

/-! # Exact thermal calibration by the intermediate value theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

structure FilterLaw (c : ℝ → ℝ) : Prop where
  cont : Continuous c
  range : ∀ y, c y ∈ Icc 0 1
  full : ∀ y ≤ 199, c y = 1

def residual (c : ℝ → ℝ) (T : ℝ) (v : Space) :=
  (energyAt T v-22.5)*c (energyAt T v)

namespace FilterLaw
variable {c : ℝ → ℝ} (h : FilterLaw c)
include h

theorem residual_dom {T : ℝ} (ht : T ∈ Icc 15 15.01) (v : Space) :
    ‖residual c T v‖ ≤ energyAt 15.01 v + 22.5 := by
  rw [residual,Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.range _).1]
  apply (mul_le_of_le_one_right (abs_nonneg _) (h.range _).2).trans
  rw [abs_le]
  unfold energyAt
  constructor <;> nlinarith [ht.1,ht.2,sq_nonneg ‖v‖]

theorem residual_cont :
    ContinuousOn (fun T => ∫ v, residual c T v ∂standard) (Icc 15 15.01) := by
  have cc := h.cont
  apply continuousOn_of_dominated (bound:=fun v => energyAt 15.01 v + 22.5)
  · intro t _
    unfold residual energyAt
    fun_prop
  · exact fun _ ht => ae_of_all _ (h.residual_dom ht)
  · exact (energy_int (by norm_num : (0:ℝ)<15.01)).add (integrable_const _)
  · apply ae_of_all
    intro v
    unfold residual energyAt
    fun_prop

theorem bracket {T : ℝ} (ht : T ∈ Icc 15 15.01) :
    (∫ v, residual c T v ∂standard) ∈ Icc (3*T/2-22.5-0.003) (3*T/2-22.5) := by
  have pt : 0 < T := by linarith [ht.1]
  have ii := energy_int pt
  have iq : Integrable (residual c T) standard := by
    have cc := h.cont
    exact ((energy_int (by norm_num : (0:ℝ)<15.01)).add
      (integrable_const 22.5)).mono' (by unfold residual energyAt; fun_prop)
        (ae_of_all _ (h.residual_dom ht))
  let tail := fun v => if 199 < energyAt T v then energyAt T v else 0
  have it : Integrable tail standard :=
    ii.indicator (s:={v | 199 < energyAt T v}) (measurableSet_lt measurable_const (by unfold energyAt; fun_prop))
  have ib : Integrable (fun v => energyAt T v - 22.5) standard :=
    ii.sub (integrable_const _)
  have e : (∫ v, energyAt T v - 22.5 ∂standard) = 3*T/2-22.5 := by
    rw [integral_sub ii (integrable_const _),energy_mean,integral_const,probReal_univ,one_smul]
  rw [← e]
  constructor
  · have z := (energy_tails ht.2 pt).2
    apply le_trans (sub_le_sub_left (le_of_lt z) _)
    rw [← integral_sub ib it]
    apply integral_mono (ib.sub it) iq
    intro v
    simp only [residual,Pi.sub_apply,tail]
    split
    · rename_i b
      nlinarith [(h.range (energyAt T v)).1]
    · rename_i b
      rw [h.full _ (le_of_not_gt b),mul_one,sub_zero]
  · apply integral_mono iq ib
    intro v
    unfold residual
    rcases le_or_gt (energyAt T v) 199 with l|l
    · rw [h.full _ l,mul_one]
    exact mul_le_of_le_one_right (by linarith) (h.range _).2

theorem calibrate : ∃ T ∈ Icc (15:ℝ) 15.01, (∫ v, residual c T v ∂standard) = 0 := by
  apply intermediate_value_Icc (by norm_num) h.residual_cont
  constructor
  · linarith [(h.bracket (T:=15) (by constructor <;> norm_num)).2]
  · linarith [(h.bracket (T:=15.01) (by constructor <;> norm_num)).1]

end FilterLaw

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
