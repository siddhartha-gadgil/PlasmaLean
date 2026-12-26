/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Dependence of the pulled-back Neumann correction on the shape

The data space `D` can include both the boundary datum and a collar-supported
source. The reference solver `S` returns a gradient in the Banach space `G`.
The perturbation `A x` inserts the extra source from the change of variables.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Neumann
open Filter Topology

variable {X D G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- This formula solves the fixed-point equation wherever the operator is invertible. -/
def solve (S : D →L[ℝ] G) (A : X → G →L[ℝ] D) (b : X → D) (x : X) : G :=
  (ContinuousLinearMap.id ℝ G - S.comp (A x)).inverse (S (b x))

theorem solve_local (S : D →L[ℝ] G) {A : X → G →L[ℝ] D} {b : X → D}
    (hA : ContDiffAt ℝ 1 A 0) (hb : ContDiffAt ℝ 1 b 0) (az : A 0 = 0) :
    ContDiffAt ℝ 1 (solve S A b) 0 ∧
      (∀ᶠ x in 𝓝 0, ∀ v : G, v = S (b x + A x v) ↔ v = solve S A b x) ∧
      solve S A b 0 = S (b 0) ∧
      HasFDerivAt (solve S A b) (S.comp
        (fderiv ℝ b 0 + (fderiv ℝ A 0).flip (S (b 0)))) 0 := by
  let T := fun x => ContinuousLinearMap.id ℝ G - S.comp (A x)
  have ct : ContDiffAt ℝ 1 T 0 :=
    contDiffAt_const.sub ((contDiffAt_const (c := S)).clm_comp hA)
  have inv : (T 0).IsInvertible := by
    simp only [T,az,ContinuousLinearMap.comp_zero,sub_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ G,rfl⟩
  have local_inv : ∀ᶠ x in 𝓝 0, (T x).IsInvertible :=
    ct.continuousAt.eventually inv.eventually_nhds
  have eq : ∀ᶠ x in 𝓝 0, ∀ v : G, v = S (b x + A x v) ↔ v = solve S A b x := by
    filter_upwards [local_inv] with x hx
    intro v
    rw [map_add,← sub_eq_iff_eq_add]
    change T x v = S (b x) ↔ v = (T x).inverse (S (b x))
    rw [← hx.injective.eq_iff (a := v),hx.self_apply_inverse]
  have smooth : ContDiffAt ℝ 1 (solve S A b) 0 :=
    ((inv.contDiffAt_map_inverse (n := 1)).comp 0 ct).clm_apply (S.contDiff.contDiffAt.comp 0 hb)
  have base := (eq.self_of_nhds (solve S A b 0)).mpr rfl
  rw [az,zero_apply,add_zero] at base
  refine ⟨smooth,eq,base,?_⟩
  have rhs := S.hasFDerivAt.comp (0 : X) (((hb.differentiableAt one_ne_zero).hasFDerivAt).add
    ((hA.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (smooth.differentiableAt one_ne_zero).hasFDerivAt))
  rw [az,ContinuousLinearMap.zero_comp,zero_add,base] at rhs
  apply rhs.congr_of_eventuallyEq
  filter_upwards [eq] with x hx
  exact (hx _).mpr rfl

/-- At a reference field already tangent to the boundary, only the variation
of the datum contributes to the first-order correction. -/
theorem solve_tangent (S : D →L[ℝ] G) {A : X → G →L[ℝ] D} {b : X → D}
    (hA : ContDiffAt ℝ 1 A 0) (hb : ContDiffAt ℝ 1 b 0)
    (az : A 0 = 0) (bz : b 0 = 0) :
    ContDiffAt ℝ 1 (solve S A b) 0 ∧
      (∀ᶠ x in 𝓝 0, ∀ v : G, v = S (b x + A x v) ↔ v = solve S A b x) ∧
      solve S A b 0 = 0 ∧ HasFDerivAt (solve S A b) (S.comp (fderiv ℝ b 0)) 0 := by
  simpa only [bz,map_zero,add_zero] using solve_local S hA hb az

end PlasmaLean.Circular.CoilControl.Neumann
