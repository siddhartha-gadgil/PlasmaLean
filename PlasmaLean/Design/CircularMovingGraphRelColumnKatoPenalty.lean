/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoBox

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

open Translate
variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α η N : ℝ}
    {χ W : ℝ → Y → ℝ} {K : Set Y}

def rhsRaw (χ W Q : ℝ → Y → ℝ) (V : ℝ → Y → Y) (t : ℝ) (x : Y) :=
  χ t x * |Q t x - dt W t x - acting W V t x|

theorem rhs_conf {V : ℝ → Y → Y} {G : ℝ → Y → ℝ} (v : Confined T V) (q : Confined T G)
    (c : Probe T K χ) (w : ContDiff ℝ 1 (Function.uncurry W)) :
    Confined T (rhsRaw χ W G V) :=
  (confined c.smooth.continuous).mul
    (((q.sub (confined (dt_cont w))).sub (action v w)).through continuous_abs)

private theorem radius {x : Y} {b : ℝ} (a : 0 ≤ α) (k : 0 < b)
    (l : b ≤ ‖x.2‖) (p : ‖x.2‖ ≤ N) :
    (softRate α b x.2)⁻¹ ≤ N^3/α := by
  rw [softRate_eq α k l,inv_div]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) p _) a

theorem penalty {e q u v a b w B R : ℝ} (s : Fin 3 → ℝ) (c : |w| ≤ B)
    (p : 0 < R) (h : 0 ≤ a) (j : a⁻¹ ≤ b) :
    |w * (|q+e-v| + R * (∑ i, (s i)^2 / a)) - w * (|u-v|)| ≤
      B * (|q-u| + |e|) + R * (B * b * (∑ i, |s i|^2)) := by
  have t : 0 ≤ B := (abs_nonneg _).trans c
  have l : |(|q+e-v| - |u-v|)| ≤ |q-u| + |e| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      rw [sub_sub_sub_cancel_right,show q+e-u=q-u+e by ring]
      exact abs_add_le _ _)
  have g : 0 ≤ R * (∑ i, (s i)^2 / a) := by positivity
  rw [← mul_sub,abs_mul,add_sub_right_comm]
  have z := (abs_add_le (|q+e-v| - |u-v|) (R * (∑ i, (s i)^2 / a))).trans
    (add_le_add l (abs_of_nonneg g).le)
  apply (mul_le_mul c z (abs_nonneg _) t).trans
  rw [mul_add]
  apply add_le_add le_rfl
  simp_rw [sq_abs,div_eq_mul_inv,← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_left j (show 0 ≤ B*R*(∑ i, s i^2) by positivity)]

theorem penalty_point {a b B R : ℝ} (i : Fin 6) (pα : 0 ≤ α) (pb : 0 < b)
    (t : ℝ) (x : Y) (m : |χ t x| ≤ B) (l : b ≤ ‖x.2‖) (h : ‖x.2‖ ≤ N) (p : 0 < R) :
    |rhs R χ W (source r Q i a b) (fun y => softRate α b y.2) (speciesFlow r i)
       (error r i α a b) t x - rhsRaw χ W (slice (Q i)) (speciesFlow r i) t x| ≤
      B * (|sweep (slice (Q i) t) (rectangle a b) x - slice (Q i) t x| +
        |driftError (speciesPhase r i t) (rectangle a b) (speciesFlow r i t) x|) +
      R * (B * (N^3/α) * (∑ j, |error r i α a b t j x|^2)) := by
  unfold rhs cost rhsRaw source acting
  rw [sub_sub,sub_sub (slice (Q i) t x)]
  exact penalty (fun j => error r i α a b t j x) m p
    (div_nonneg pα (pow_nonneg (Real.sqrt_nonneg _) _)) (radius pα pb l h)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
