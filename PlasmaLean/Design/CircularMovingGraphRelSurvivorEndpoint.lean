/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurvivorEquality

/-! # A nonzero continuous selected marginal cannot be constant on the fuel law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract Fields Real
open scoped NNReal RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Kernel

/-- A continuous response vanishing off the incident window cannot be
a positive constant on the surviving particles. Multiplication by the
response itself extends the two possible values to the full space. -/
theorem conditional_not_constant {θ a : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01)
    {g : Space → ℝ} (c : Continuous g) (ha : 0 < a)
    (off : ∀ x, window (energyAt θ x) = 0 → g x = 0) :
    ¬ ∀ᵐ x ∂law ht, g x = a := by
  intro e
  let d := window_filter.cut ht
  have md : Measurable (fun x => ENNReal.ofReal (d.c x / d.mass)) :=
    (d.mc.div_const _).ennreal_ofReal
  have m : Measurable (fun x => ENNReal.ofReal (gasMax 1 x)) := by unfold gasMax; fun_prop
  have b := (ae_withDensity_iff m).mp ((ae_withDensity_iff md).mp e)
  have j : (fun x => g x * (g x-a)) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [b] with x k
    by_cases w : d.c x = 0
    · rw [off x w,zero_mul]
    have z := k (ENNReal.ofReal_ne_zero_iff.mpr (gasMax_pos zero_lt_one _))
      (ENNReal.ofReal_ne_zero_iff.mpr
        (div_pos (lt_of_le_of_ne (d.range x).1 (Ne.symm w)) d.positive))
    rw [z,sub_self,mul_zero]
  have f := (Continuous.ae_eq_iff_eq volume (c.mul (c.sub continuous_const))
    continuous_const).mp j
  obtain ⟨x,hx⟩ := exists_norm_eq Space (show (0:ℝ) ≤ 4 by norm_num)
  have z := off x (window_off _ (by rw [energyAt,hx]; linarith [ht.1]))
  obtain ⟨y,hy⟩ := e.exists
  obtain ⟨w,hw⟩ := intermediate_value_univ x y c
    (show a/2 ∈ Icc (g x) (g y) from ⟨by linarith,by linarith⟩)
  have h : g w * (g w - a) = 0 := congrFun f w
  exact (mul_ne_zero (by linarith : g w ≠ 0) (by linarith : g w-a ≠ 0)) h

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
