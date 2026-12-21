/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureTrace

/-! # Symmetry of the tangential derivative of a closed pressure trace -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open Fields
open scoped RealInnerProductSpace

theorem trace_symmetry {K Y : ℝ × ℝ → Space} {G : ℝ × ℝ → ℝ}
    (ck : ContDiff ℝ 2 K) (cy : ContDiff ℝ 1 Y) (cg : ContDiff ℝ 2 G)
    (dual : ∀ q v, ⟪Y q,fderiv ℝ K q v⟫ = fderiv ℝ G q v) (q u v : ℝ × ℝ) :
    ⟪fderiv ℝ Y q u,fderiv ℝ K q v⟫ = ⟪fderiv ℝ Y q v,fderiv ℝ K q u⟫ := by
  have dk := (ck.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have dg := (cg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero q
  have pair (a b : ℝ × ℝ) :
      ⟪Y q,fderiv ℝ (fderiv ℝ K) q a b⟫ + ⟪fderiv ℝ Y q a,fderiv ℝ K q b⟫ =
        fderiv ℝ (fderiv ℝ G) q a b := by
    have db : DifferentiableAt ℝ (fun _ : ℝ × ℝ => b) q := differentiableAt_const _
    have eq := fderiv_inner_apply ℝ (cy.differentiable one_ne_zero q) (dk.clm_apply db) a
    simp_rw [dual] at eq
    simpa [fderiv_clm_apply dg db,fderiv_clm_apply dk db] using eq.symm
  have e := pair u v
  rw [ck.contDiffAt.isSymmSndFDerivAt (by simp) u v,
      cg.contDiffAt.isSymmSndFDerivAt (by simp) u v] at e
  exact add_left_cancel (e.trans (pair v u).symm)

end PlasmaLean.Circular.Construction.Flow
