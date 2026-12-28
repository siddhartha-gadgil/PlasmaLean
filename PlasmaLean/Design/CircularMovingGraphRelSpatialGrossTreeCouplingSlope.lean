/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingCap

/-! # Uniform polynomial approximation of absolute value with convexity and unit Lipschitz bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


namespace Cap
open Polynomial

theorem center (n : ℕ) : (smooth n).eval 0 = error n := by
  induction n with
  | zero => simp [smooth,error]
  | succ n ih =>
    rw [value_step,ih,error]
    simp
    field_simp
    ring

theorem edge (n : ℕ) {t : ℝ} (w : t^2 = 1) : (smooth n).eval t = 1 := by
  induction n with
  | zero => simp [smooth]
  | succ n ih => simp [value_step,ih,w]

theorem slope_edge (n : ℕ) {t : ℝ} (w : t^2 = 1) :
    (derivative (smooth (n+1))).eval t = t := by
  induction n with
  | zero => rw [slope_step]; simp [smooth,error]
  | succ n ih => simp [slope_step,ih,w]

theorem convex (n : ℕ) (t : ℝ) (w : t ∈ Icc (-1:ℝ) 1) :
    0 ≤ (derivative (derivative (smooth n))).eval t := by
  cases n with
  | zero => simp [smooth]
  | succ n =>
    rw [curvature]
    have := error_pos n
    have : 0 ≤ 1 - t^2 := by nlinarith [w.1,w.2]
    positivity

theorem slope (n : ℕ) (t : ℝ) (w : t ∈ Icc (-1:ℝ) 1) :
    |(derivative (smooth n)).eval t| ≤ 1 := by
  cases n with
  | zero => simp [smooth]
  | succ n =>
    let q := derivative (smooth (n+1))
    have k : MonotoneOn (fun s => q.eval s) (Icc (-1:ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) q.continuous.continuousOn
        (fun x _ => (q.hasDerivAt x).hasDerivWithinAt)
        (fun x b => convex _ x (interior_subset b))
    have u : q.eval (-1) = -1 := slope_edge n (by norm_num)
    have v : q.eval 1 = 1 := slope_edge n (by norm_num)
    exact abs_le.mpr ⟨u.ge.trans (k (by norm_num) w w.1),(k w (by norm_num) w.2).trans v.le⟩

theorem lip (n : ℕ) {t s : ℝ} (w : t ∈ Icc (-1:ℝ) 1) (z : s ∈ Icc (-1:ℝ) 1) :
    (smooth n).eval s - (smooth n).eval t ≤ |s - t| := by
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => ((smooth n).hasDerivAt x).hasDerivWithinAt)
    (fun x h => by rw [Real.norm_eq_abs]; exact slope n x h)
    (convex_Icc (-1:ℝ) 1) w z
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at k
  exact (le_abs_self _).trans k

/-- A polynomial majorant of absolute value with the two derivative
bounds required by the diffusion chain rule. -/
theorem exists_smooth {ε : ℝ} (h : 0 < ε) :
    ∃ p : ℝ[X], ∀ t : ℝ, |t| ≤ 1 →
      |t| ≤ p.eval t ∧ p.eval t ≤ |t| + ε ∧
      |(derivative p).eval t| ≤ 1 ∧ 0 ≤ (derivative (derivative p)).eval t := by
  obtain ⟨n,k⟩ := error_small h
  refine ⟨smooth n,?_⟩
  intro t v
  have w := abs_le.mp v
  refine ⟨?_,?_,slope n t w,convex n t w⟩
  · have a := lip n w (s:=1) (by norm_num)
    have b := lip n w (s:= -1) (by norm_num)
    rw [edge _ (by norm_num),abs_of_nonneg (by linarith [w.2])] at a
    rw [edge _ (by norm_num),abs_of_nonpos (by linarith [w.1])] at b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have a := lip n (t:=0) (by norm_num) w
  rw [center,sub_zero] at a
  linarith

end Cap

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
