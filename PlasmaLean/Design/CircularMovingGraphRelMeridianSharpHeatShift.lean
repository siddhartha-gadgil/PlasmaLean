/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatLaunch

/-! # Uniform translations at positive lag -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

theorem first_small (pu : 0 < u) (x : ℝ) : |first u x| ≤ 1/u := by
  let q := |x| / (2*√u)
  have k := sqrt_pos_of_pos pu
  have q₂ : q^2 = x^2/(4*u) := by
    rw [show q = _ from rfl,div_pow,mul_pow,sq_abs,sq_sqrt pu.le]
    norm_num
  have e : q ≤ exp (x^2/(4*u)) := by
    rw [← q₂]
    exact le_trans (by nlinarith [sq_nonneg (q-1)]) (add_one_le_exp _)
  rw [first,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*u),
    abs_of_pos (bell_pos pu _),bell,neg_div,exp_neg]
  calc
    _ = q / exp (x^2/(4*u)) * (1/u) := by unfold q; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (exp_pos _)).mpr e)

theorem bell_dist (pu : 0 < u) (x y : ℝ) :
    |bell u x - bell u y| ≤ 1/u * |x-y| := by
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=first u) ?_ ?_
    convex_univ (mem_univ y) (mem_univ x)
  · intro t _
    have k := bell_deriv (hasDerivAt_const t u) (hasDerivAt_id' t) pu
    simpa using k.hasDerivWithinAt (s:=univ)
  intro t _
  rw [Real.norm_eq_abs]
  exact first_small pu t

theorem probe_dist (pa : 0 < a) (pr : 0 < R) (pα : 0 < α i) (D : ℝ) (ps : 0 < s) :
    ∃ C ≥ (0:ℝ), ∀ {t T b : ℝ}, 0 < b → T-t = s →
      ∀ (z w : ℝ) (x p : Space), p ∈ closedBall (0:Space) D →
      |probe pa (Flux.cap pr) D T b z (masses i) (α i) (t,x,p) -
       probe pa (Flux.cap pr) D T b w (masses i) (α i) (t,x,p)| ≤ C * |z-w| := by
  obtain ⟨K,k,l⟩ := spread_floor pa (masses_pos i) pα D
  refine ⟨K^2/s^3,by positivity,?_⟩
  intro t T b pb h z w x p hp
  have q := variance_pos (spread_pos pa (masses_pos i) pα) pb s p
  have e : 1 / variance (spread pa (masses i) (α i)) s b p ≤ K^2/s^3 :=
    (div_le_div_iff₀ q (by positivity)).mpr (by rw [one_mul]; exact l p hp b s ps.le)
  unfold probe packet profile
  rw [←mul_sub,←mul_sub,←mul_sub,abs_mul,abs_mul,abs_mul,h]
  have c : |Spatial.clock t| ≤ 1 := by
    rw [abs_of_nonneg Spatial.clock.nonneg]; exact Spatial.clock.le_one
  have d := gate_bounds pa D p
  have g : |gate pa D p| ≤ 1 := by rw [abs_of_nonneg d.1]; exact d.2
  apply le_trans (mul_le_of_le_one_left (by positivity) c)
  apply le_trans (mul_le_of_le_one_left (by positivity) (mask_bound pr x))
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) g)
  apply le_trans (bell_dist q _ _)
  unfold shift
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_left,abs_sub_comm w]
  exact mul_le_mul_of_nonneg_right e (abs_nonneg _)


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
