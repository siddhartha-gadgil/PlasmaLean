/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonEstimate
public import PlasmaLean.Design.CircularCircleLimit

/-! # Convergence criterion for circle corrections with summable losses -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

def graph (r : ℝ) (U V : ℝ → ℝ) (t : ℝ) : Plane := (t+U t,r+V t)

variable {τ s r ε : ℝ} {E : Plane → Plane}
    {U V : ℕ → ℝ → ℝ} {c a : ℕ → ℝ} {W : ℕ → ℝ → Plane} {ξ h : ℕ → ℝ → ℝ}

/-- One budget pays for increments, their angular Lipschitz constants
and the derivative of the old defect after division by the twist scale. -/
structure Iteration (τ s r : ℝ) (E : Plane → Plane) (U V : ℕ → ℝ → ℝ) (c a : ℕ → ℝ)
    (W : ℕ → ℝ → Plane) (ξ h : ℕ → ℝ → ℝ) : Prop where
  start : U 0 = 0 ∧ V 0 = 0
  periodic : ∀ n, Function.Periodic (U n) (2*π) ∧ Function.Periodic (V n) (2*π)
  tangent : ∀ n t, HasDerivAt (graph r (U n) (V n)) (W n t) t
  step : ∀ n, FrameStep τ s (shift τ s r) (c n) E (graph r (U n) (V n)) (W n)
    (ξ n) (h n) (c (n+1)-c n)
  update : ∀ n, graph r (U (n+1)) (V (n+1)) =
    graph r (U n) (V n) + correction (W n) (ξ n) (h n)
  bounds : ∀ n t, |ξ n t| ≤ a n ∧ ‖correction (W n) (ξ n) (h n) t‖ ≤ a n ∧
    |c (n+1)-c n| ≤ a n ∧
    ‖deriv (defect τ s (shift τ s r) (c n) E (graph r (U n) (V n))) t‖ ≤ s^2*a n
  lip : ∀ n t u, |(U (n+1) t-U n t) - (U (n+1) u-U n u)| ≤ a n*|t-u|
  summable : Summable a
  budget : ∑' n, a n ≤ 1/2

variable (it : Iteration τ s r E U V c a W ξ h)

include it in
theorem Iteration.increment (n : ℕ) (t : ℝ) :
    |U (n+1) t-U n t| ≤ a n ∧ |V (n+1) t-V n t| ≤ a n ∧ |c (n+1)-c n| ≤ a n := by
  have eq := congrFun (it.update n) t
  have e : correction (W n) (ξ n) (h n) t =
      (U (n+1) t-U n t,V (n+1) t-V n t) := by
    rw [← sub_eq_iff_eq_add' |>.mpr eq]
    ext <;> simp [graph]
  obtain ⟨_,b,hc,_⟩ := it.bounds n t
  rw [e,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at b
  exact ⟨b.1,b.2,hc⟩

include it in
theorem Iteration.control (n : ℕ) (t u : ℝ) :
    |V n t| ≤ 1 ∧ |U n t-U n u| ≤ |t-u|/2 := by
  have total := it.summable.sum_le_tsum (Finset.range n)
    (fun i _ => (abs_nonneg _).trans (it.bounds i t).1)
  have lim := total.trans it.budget
  have v : |V n t| ≤ ∑ i ∈ Finset.range n, a i := by
    rw [← sub_zero (V n t),← show V 0 t = 0 by rw [it.start.2]; rfl,← Finset.sum_range_sub (fun i => V i t)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (it.increment i t).2.1)
  have w : |U n t-U n u| ≤ (∑ i ∈ Finset.range n, a i)*|t-u| := by
    let f := fun i => U i t-U i u
    have e : U n t-U n u = ∑ i ∈ Finset.range n, (f (i+1)-f i) := by
      rw [Finset.sum_range_sub]; simp [f,it.start.1]
    rw [e,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [show f (i+1)-f i = U (i+1) t-U i t-(U (i+1) u-U i u) by unfold f; ring]
    exact it.lip i t u
  exact ⟨v.trans (lim.trans (by norm_num)),
    w.trans ((mul_le_mul_of_nonneg_right lim (abs_nonneg _)).trans_eq (by ring))⟩

include it in
theorem Iteration.solution (hr : r ∈ Icc 2 4) (sm : SmallError 2 ε 1 5 E) (he : ε ≤ 1) :
    CircleSolution τ s r E := by
  let X := fun n => graph r (U n) (V n)
  have mem (n : ℕ) (t : ℝ) : (X n t).2 ∈ Icc 1 5 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (it.control n t t).1
    change r + V n t ∈ Icc 1 5
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have cn (n) : Continuous (X n) :=
    continuous_iff_continuousAt.mpr (fun t => (it.tangent n t).continuousAt)
  have cu (n) : Continuous (U n) := by
    have eq : U n = fun t => (X n t).1 - t := by funext t; simp [X,graph]
    rw [eq]; exact (cn n).fst.sub continuous_id
  have cv (n) : Continuous (V n) := by
    have eq : V n = fun t => (X n t).2 - r := by funext t; simp [X,graph]
    rw [eq]; exact (cn n).snd.sub continuous_const
  apply circle_limit hr (fun x hx => (sm.second x hx).1.continuousAt) cu cv
    (fun n => (it.periodic n).1) (fun n => (it.periodic n).2)
    (fun n t => (it.control n t t).1) (fun n t u => (it.control n t u).2)
    it.summable it.increment
  intro t
  let d := fun n => defect τ s (shift τ s r) (c n) E (X n) t
  have lim : Tendsto d atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have bound (n : ℕ) : ‖d (n+1)‖ ≤ s^2*(2*(a n)^2) := by
      have m := mem (n+1) t
      unfold X at m
      rw [it.update] at m
      obtain ⟨cx,cv',_,cd⟩ := it.bounds n t
      have e := (it.step n).quadratic sm he (it.tangent n t) (it.tangent n _) (mem n t) m cx cv' cd
      rw [add_sub_cancel,← it.update] at e
      exact e
    apply squeeze_zero_norm bound
    simpa using ((it.summable.tendsto_atTop_zero.pow 2).const_mul 2).const_mul (s^2)
  constructor
  · convert (continuous_fst.tendsto _ |>.comp lim).neg using 1
    · funext n
      simp [d,defect,twistStep,X,graph,shift,up]
      ring
    · simp
  · convert (continuous_snd.tendsto _ |>.comp lim).neg using 1
    · funext n
      simp [d,defect,twistStep,X,graph,up]
      ring
    · simp

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
