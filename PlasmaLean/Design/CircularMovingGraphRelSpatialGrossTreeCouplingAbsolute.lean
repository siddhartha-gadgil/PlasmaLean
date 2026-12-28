/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingChain

/-! # Closed diffusion tests admit one-sided regularization of absolute value -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Interval

namespace Gross.Transition


variable {X : Type} {T : Tests X} {a : X → ℝ}

/-- A regularized absolute value of the initial test. The inequality on
the negative generator is exact, even when the generator is unbounded. -/
theorem Closed.absolute [TopologicalSpace X] [CompactSpace X]
    (p : Closed T a) (b : ∀ x, 0 ≤ a x)
    {u : Jet X} (m : u ∈ T) (c : Continuous u.1) {ε : ℝ} (e : 0 < ε) :
    ∃ v ∈ T, ∀ x, |u.1 x| ≤ v.1 x ∧ v.1 x ≤ |u.1 x| + ε ∧ -v.2.1 x ≤ |u.2.1 x| := by
  let f : C(X,ℝ) := ⟨u.1,c⟩
  let B := ‖f‖ + 1
  have l : 0 < B := by unfold B; positivity
  obtain ⟨q,k⟩ := Cap.exists_smooth (div_pos e l)
  let h : Jet X := B⁻¹ • u
  refine ⟨B • Jet.compose a h q,T.smul_mem _ (p.chain (T.smul_mem _ m) q),?_⟩
  intro x
  have j : |u.1 x| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (f.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)
  have g : |h.1 x| ≤ 1 := by
    change |B⁻¹ * u.1 x| ≤ 1
    rw [abs_mul,abs_inv,abs_of_pos l,inv_mul_le_iff₀ l,mul_one]
    exact j
  obtain ⟨d,r,s,t⟩ := k _ g
  have i : B * |h.1 x| = |u.1 x| := by
    change B * |B⁻¹ * u.1 x| = _
    rw [abs_mul,abs_inv,abs_of_pos l,mul_inv_cancel_left₀ l.ne']
  refine ⟨i.ge.trans (mul_le_mul_of_nonneg_left d l.le),?_,?_⟩
  · change B * q.eval (h.1 x) ≤ _
    apply (mul_le_mul_of_nonneg_left r l.le).trans
    rw [mul_add,i,mul_div_cancel₀ _ l.ne']
  let D := Polynomial.derivative q
  have w : 0 ≤ B * ((Polynomial.derivative D).eval (h.1 x) * Jet.bracket a h h x) :=
    mul_nonneg l.le (mul_nonneg t (Jet.nonneg _ _ b _))
  have z : -(D.eval (h.1 x) * u.2.1 x) ≤ |u.2.1 x| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) s
  change -(B * (D.eval (h.1 x) * (B⁻¹ * u.2.1 x) +
    (Polynomial.derivative D).eval (h.1 x) * Jet.bracket a h h x)) ≤ _
  rw [mul_add,mul_left_comm B (D.eval _) _,mul_inv_cancel_left₀ l.ne']
  linarith

end Gross.Transition

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
