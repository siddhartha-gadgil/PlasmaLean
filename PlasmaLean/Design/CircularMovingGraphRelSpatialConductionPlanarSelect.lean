/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeak

/-! # A smooth calibration selects the upwind state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

private theorem sharp (x y : ℝ) {ε : ℝ} (pe : 0 < ε) (hy : |x-y| ≤ ε) :
    |x / √(x^2 + ε^2)| ≤ 1 ∧ |y| ≤ x / √(x^2 + ε^2) * y + 3*ε := by
  let s := √(x^2 + ε^2)
  have ps : 0 < s := by unfold s; positivity
  have eq : s^2 = x^2 + ε^2 := Real.sq_sqrt (by positivity)
  have ax : |x| ≤ s := by nlinarith [sq_abs x]
  have ae : ε ≤ s := by nlinarith [sq_nonneg x]
  have p : |x/s| ≤ 1 := by rw [abs_div,abs_of_pos ps]; exact (div_le_one ps).mpr ax
  have u : |x| ≤ x / s * x + ε := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ ps]
    nlinarith [mul_le_mul_of_nonneg_right ax ps.le]
  have v : x / s * (x-y) ≤ ε := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul p hy (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have w : |y| ≤ ε + |x| := by
    have j := abs_sub_le y x 0
    rw [sub_zero,sub_zero,abs_sub_comm y] at j
    exact j.trans (add_le_add hy le_rfl)
  exact ⟨p,by change |y| ≤ x / s * y + 3*ε; linarith⟩

/-- The label varies smoothly in momentum, has norm at most one, and
pairs with the jump up to a uniform error. This works when the jump
changes sign or vanishes. -/
theorem label (a : Launch l L) (b : Launch r₀ L) (i : Fin 6) {ε : ℝ} (pe : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ p, |f p| ≤ 1 ∧ gap l r₀ i p ≤ f p * (r₀.val (i,p) - l.val (i,p)) + 3*ε := by
  obtain ⟨g,c,k,near⟩ := smooth_gap a b i pe
  have p : ∀ x, 0 < g x ^ 2 + ε^2 := fun _ => by positivity
  refine ⟨fun x => g x / √(g x ^ 2 + ε^2),?_,?_,?_⟩
  · exact c.div (((c.pow 2).add contDiff_const).sqrt (fun x => (p x).ne'))
      (fun x => (Real.sqrt_pos.mpr (p x)).ne')
  · simp only [div_eq_mul_inv]
    exact k.mul_right
  intro x
  rw [gap,abs_sub_comm]
  exact sharp _ _ pe (near x)

private theorem signed_le {f : ℝ} (p : |f| ≤ 1) (x : ℝ) : f * x ≤ |x| := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) p)

theorem select {a b g x f Q ε : ℝ} (p : |f| ≤ 1) (j : |a-b| ≤ f*(b-a) + 3*ε)
    (le : |x| ≤ Q) (pe : 0 < ε) :
    |x| * |g - (if x < 0 then a else b)| ≤
      Q * ((|g-a| + |g-b| - |a-b|) + 3*ε) +
      x * f * ((if x < 0 then a else b) - g) := by
  have pos : 0 ≤ (|g-a| + |g-b| - |a-b|) + 3*ε := by
    linarith [abs_sub_le a g b, abs_sub_comm a g]
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right le pos) _)
  split_ifs with hx
  · rw [abs_of_neg hx]
    have u := signed_le p (b-g)
    rw [abs_sub_comm b] at u
    have t : |g-a| ≤ (|g-a| + |g-b| - |a-b|) + 3*ε + f*(g-a) := by linarith
    have px := (neg_pos.mpr hx).le
    linear_combination (-x) * t
  · have px := not_lt.mp hx
    rw [abs_of_nonneg px]
    have t : |g-b| ≤ (|g-a| + |g-b| - |a-b|) + 3*ε + f*(b-g) := by
      linarith [signed_le p (g-a)]
    linear_combination x * t

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
