/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDomains
public import PlasmaLean.Design.CircularCoreCharts

/-! # Tangency is independent of the embedded parametrization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

theorem transfer_tangent {R z A b : ℝ → ℝ → ℝ} {W : Space → Space}
    (i : EmbeddedTorus R z) (o : EmbeddedTorus A b)
    (eq : range (torusMap R z) = range (torusMap A b))
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = W (torusMap R z q)) :
    ∀ q, ∃ v, fderiv ℝ (torusMap A b) q v = W (torusMap A b q) := by
  intro q
  let K := torusMap A b
  let Y := torusMap R z
  have ck : ContDiff ℝ 2 K := o.toPeriodicC2Torus.contDiff_torusMap
  have cy : ContDiff ℝ 2 Y := i.toPeriodicC2Torus.contDiff_torusMap
  obtain ⟨p,hp⟩ := eq.symm.subset (mem_range_self q)
  change Y p = K q at hp
  obtain ⟨v,hv⟩ := tan p
  change fderiv ℝ Y p v = W (Y p) at hv
  let D := fderiv ℝ K q
  obtain ⟨S,hS⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (o.immersion q))
  let L := S.toContinuousLinearMap
  let F := L ∘ K
  let E := ContinuousLinearEquiv.refl ℝ Plane
  have cf : ContDiffAt ℝ 2 F q := (L.contDiff.comp ck).contDiffAt
  have df : HasFDerivAt F (E : Plane →L[ℝ] Plane) q := by
    have e : L.comp D = (E : Plane →L[ℝ] Plane) := by
      apply ContinuousLinearMap.ext
      intro u
      exact DFunLike.congr_fun hS u
    rw [← e]
    exact L.hasFDerivAt.comp q (ck.differentiable (by norm_num) q).hasFDerivAt
  have n : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let G := cf.localInverse df n
  have dg : DifferentiableAt ℝ G (F q) := (cf.to_localInverse df n).differentiableAt n
  have left : ∀ᶠ y in 𝓝 q, G (F y) = y := (cf.hasStrictFDerivAt df n).eventually_left_inverse
  let H := G ∘ L ∘ Y
  have hq : H p = q := by simp only [H,Function.comp_apply,hp]; exact left.self_of_nhds
  have dh : DifferentiableAt ℝ H p := by
    have e : (L ∘ Y) p = F q := by rw [Function.comp_apply,hp]; rfl
    rw [← e] at dg
    exact dg.comp p (L.differentiableAt.comp p (cy.differentiable (by norm_num) p))
  have near : K ∘ H =ᶠ[𝓝 p] Y := by
    have tend : Tendsto Y (𝓝 p) (𝓝 (K q)) := hp ▸ cy.continuous.continuousAt.tendsto
    filter_upwards [tend.eventually (o.patch (s := {y | G (F y) = y}) left)] with u hu
    obtain ⟨y,hy,ey⟩ := hu (eq.subset (mem_range_self u))
    change K (G (L (Y u))) = Y u
    change K y = Y u at ey
    rw [← ey,show G (L (K y)) = y from hy]
  refine ⟨fderiv ℝ H p v,?_⟩
  have e := near.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (ck.differentiable (by norm_num) (H p)) dh,hq] at e
  change fderiv ℝ K q (fderiv ℝ H p v) = W (K q)
  rw [← hp,← hv,← e]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist
