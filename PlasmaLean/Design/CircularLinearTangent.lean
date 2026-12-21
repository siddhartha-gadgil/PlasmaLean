/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularCompactCollar
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Linear control of the normal field component from boundary tangency -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz
open Set Matrix

/-- Compare the normal component to its zero value at a nearby boundary point.
Compactness supplies a common Lipschitz constant without convexity of the collar. -/
theorem linear_tangent {width : ℝ} {B n : Vec3 → Vec3} {r : Vec3 → ℝ}
    (cp : IsCompact {y | r y ∈ Icc 0 width})
    (hb : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 B y)
    (hn : ∀ y, r y ∈ Icc 0 width → ContDiffAt ℝ 1 n y)
    (tan : ∀ y, r y = 0 → B y ⬝ᵥ n y = 0)
    (near : ∀ y, r y ∈ Icc 0 width → ∃ z, r z = 0 ∧ dist y z ≤ r y) :
    ∃ k : ℝ, ∀ y, r y ∈ Icc 0 width → |B y ⬝ᵥ n y| ≤ k * r y := by
  let g := fun y => B y ⬝ᵥ n y
  have loc : LocallyLipschitzOn {y | r y ∈ Icc 0 width} g := by
    intro y hy
    have cg : ContDiffAt ℝ 1 g y := by
      have b := contDiffAt_pi.mp (hb y hy)
      have m := contDiffAt_pi.mp (hn y hy)
      simp only [g, dotProduct, Fin.sum_univ_three]
      exact (((b 0).mul (m 0)).add ((b 1).mul (m 1))).add ((b 2).mul (m 2))
    obtain ⟨K,U,hU,hK⟩ := cg.exists_lipschitzOnWith
    exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,hK⟩
  obtain ⟨k,hk⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cp loc
  refine ⟨k,?_⟩
  intro y hy
  obtain ⟨z,hz,d⟩ := near y hy
  have hz' : r z ∈ Icc 0 width := hz.symm ▸ (left_mem_Icc.mpr (hy.1.trans hy.2))
  have est := (hk.dist_le_mul y hy z hz').trans (mul_le_mul_of_nonneg_left d k.coe_nonneg)
  simpa only [g, tan z hz, Real.dist_eq, sub_zero] using est

end PlasmaLean.Circular.Lorentz
