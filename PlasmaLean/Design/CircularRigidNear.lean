/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRigidChart
public import PlasmaLean.Design.CircularStripBounds

/-! # A uniform lift bound on the closed action strip -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Real Set

open Filter Topology

theorem twist_near {τ : ℝ} : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ (E : Plane → Plane),
    SmallError 2 |τ| 1 5 E → ∀ r, GoodFrequency τ s r → ∀ x I, I ∈ Icc (1:ℝ) 5 →
      |(twistStep τ s E (x,I)).1 - x - CircleEquation.shift τ s r| < 2*π := by
  have c : Continuous (fun s : ℝ => s^2 * (4*|τ|)) := by fun_prop
  have tiny : ∀ᶠ s : ℝ in 𝓝 0, s^2 * (4*|τ|) < 2*π :=
    (c.tendsto 0).eventually (gt_mem_nhds (by simpa using two_pi_pos))
  filter_upwards [tiny.filter_mono nhdsWithin_le_nhds] with s hs
  intro E sm r hr x I hi
  have de := (sm.global (x,I) hi).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero,Prod.norm_def,Real.norm_eq_abs] at de
  have e := (max_lt_iff.mp de).1
  have d : |I-r| ≤ 3 := by
    apply abs_le.mpr
    constructor <;> linarith [hr.1.1,hr.1.2,hi.1,hi.2]
  have b : |τ*(I-r)+(E (x,I)).1| ≤ 4*|τ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left d (abs_nonneg τ)]
  rw [show (twistStep τ s E (x,I)).1 - x - CircleEquation.shift τ s r =
      s^2*(τ*(I-r)+(E (x,I)).1) by simp only [twistStep,CircleEquation.shift]; ring,
    abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg s)).trans_lt hs

end PlasmaLean.Circular.Construction.Flow
