/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTwist

/-! # Uniform Hamiltonian and residual bounds for the moving pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Metric JetData
namespace MetricSheet
open Setup

def pencilCap (C L F : ℝ) := 81*(3*C+F+1+C*L)

variable {t m M β N μ r C D A B J Q x y L F freq : ℝ} {q : Plan} {S T : MetricSheet t m M β}
    {z : Angles} {v : State5} {u : ℂ}

theorem SampleBounds.values (b : SampleBounds N μ r C) (d : S.Comparison T q x y D A B J Q)
    (h : S.SampleAt N μ (v.1,z.2)) (k : T.SampleAt N μ (v.1,z.2))
    (hp : ‖momentum v‖ ≤ r) (unit : ‖momentum v‖ ≤ 1) (hz : u ∈ ball (0:ℂ) 4)
    (le : ‖T.sample (v.1,z.2) 0 1 - S.sample (v.1,z.2) 0 1‖ ≤ (x-y)*L)
    (fy : |y| ≤ F) (pl : 0 ≤ L) :
    ‖d.pair.setup.H u z (position v)‖ ≤ pencilCap C L F ∧
    ‖d.pair.setup.V u z (position v)‖ ≤ pencilCap C L F := by
  have hj : ‖(1:ℂ)-1‖ ≤ r := by simpa using b.pr.le
  have a := b.control (z := z) (w := position v) h hp hj
  have a₀ := b.control (z := z) (w := (v.1,0)) h (by simpa using b.pr.le) hj
  have e := b.compare (z := z) (w := position v) h k hp hj le
  let E := 3*C+F+1+C*L
  have pc := b.pc
  have pf := (abs_nonneg _).trans fy
  have cl := mul_nonneg pc.le pl
  have pc' : C ≤ E := by unfold E; linarith
  have pd := d.pd
  have scaled : C*((x-y)*L) ≤ (x-y)/D*E := by
    rw [show C*((x-y)*L) = (x-y)/D*(C*L*D) by field_simp]
    exact mul_le_mul_of_nonneg_left (by unfold E; linarith [mul_le_mul_of_nonneg_left d.unit cl])
      (div_pos (sub_pos.mpr d.lt) pd).le
  have vel : ‖((y-D:ℝ):ℂ)-S.V z (v.1,0)‖ ≤ F+1+C := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ a₀.2.2.1)
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add fy (by rw [abs_of_pos pd]; exact d.unit))
  have ha : ‖S.anchorH (y-D) z (position v)‖ ≤ E := by
    unfold anchorH
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have diff := (norm_sub_le _ _).trans (add_le_add a.2.1 a₀.2.1)
    have term := mul_le_mul unit vel (norm_nonneg _) zero_le_one
    exact (add_le_add diff term).trans (by unfold E; linarith)
  have va : ‖S.anchorV (y-D) z (position v)‖ ≤ E := by
    unfold anchorV
    exact (norm_add_le _ _).trans ((add_le_add a.2.2.1 vel).trans (by unfold E; linarith))
  have p := div_pos (sub_pos.mpr d.lt) pd
  exact ⟨pencil_bound p (a.2.1.trans pc') (e.1.trans scaled) ha hz,
    pencil_bound p (a.2.2.1.trans pc') (e.2.1.trans scaled) va hz⟩

theorem SampleBounds.residual (b : SampleBounds N μ r C) (d : S.Comparison T q x y D A B J Q)
    (h : S.SampleAt N μ (v.1,z.2)) (k : T.SampleAt N μ (v.1,z.2))
    (hp : ‖momentum v‖ ≤ r) (unit : ‖momentum v‖ ≤ 1) (hz : u ∈ ball (0:ℂ) 4)
    (le : ‖T.sample (v.1,z.2) 0 1 - S.sample (v.1,z.2) 0 1‖ ≤ (x-y)*L)
    (fy : |y| ≤ F) (pl : 0 ≤ L)
    (fx : |freq| ≤ F) (hu : ‖v.2.1‖ ≤ 1) (hw : ‖v.2.2.2.1‖ ≤ 1)
    (hj : ‖v.2.2.1‖ ≤ 2) :
    ‖d.pair.setup.evalE u z v‖ ≤ pencilCap C L F + 2 ∧
    ‖d.pair.setup.evalR freq u z v‖ ≤ pencilCap C L F + 1 + 2*F := by
  obtain ⟨a,c⟩ := b.values d (z := z) h k hp unit hz le fy pl
  constructor
  · change ‖v.2.2.2.1 - momentum v * v.2.1 + d.pair.setup.H u z (position v)‖ ≤ _
    have m : ‖momentum v * v.2.1‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans unit
    exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hw m)) a).trans
      (by linarith))
  change ‖d.pair.setup.V u z (position v) - (v.2.1 + (freq:ℂ)*v.2.2.1)‖ ≤ _
  have m : ‖(freq:ℂ)*v.2.2.1‖ ≤ F*2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul fx hj (norm_nonneg _) ((abs_nonneg _).trans fx)
  exact (norm_sub_le _ _).trans ((add_le_add c ((norm_add_le _ _).trans (add_le_add hu m))).trans
    (by linarith))

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
