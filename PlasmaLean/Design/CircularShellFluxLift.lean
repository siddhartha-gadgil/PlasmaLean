/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellDomains
public import PlasmaLean.Design.CircularCoreCharts

/-! # Local lifts and descent through a torus parametrization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {A b : ℝ → ℝ → ℝ}

theorem shell_descend (o : EmbeddedTorus A b) {g : Plane → ℝ}
    (px : Function.Periodic g ((2*π,0):Plane)) (py : Function.Periodic g ((0,2*π):Plane)) :
    ∃ f : Space → ℝ, ∀ v, f (torusMap A b v) = g v := by
  let K := torusMap A b
  refine ⟨g ∘ Function.invFun K,?_⟩
  intro v
  obtain ⟨m,n,e⟩ := o.injective v (Function.invFun K (K v))
    (Function.invFun_eq (mem_range_self v)).symm
  change g (Function.invFun K (K v)) = g v
  rw [e,show v + (2*π*m,2*π*n) = v + m • ((2*π,0):Plane) + n • ((0,2*π):Plane)
    by ext <;> simp <;> ring,py.zsmul,px.zsmul]

theorem shell_lift {Y : ℝ → Space} (o : EmbeddedTorus A b)
    (eq : range Y ⊆ range (torusMap A b)) (p : ℝ) (cy : DifferentiableAt ℝ Y p) :
    ∃ H : ℝ → Plane, DifferentiableAt ℝ H p ∧ torusMap A b ∘ H =ᶠ[𝓝 p] Y := by
  let K := torusMap A b
  have ck : ContDiff ℝ 2 K := o.toPeriodicC2Torus.contDiff_torusMap
  obtain ⟨q,hq⟩ := eq (mem_range_self p)
  have hp : Y p = K q := hq.symm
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
  have dh : DifferentiableAt ℝ H p := by
    have e : (L ∘ Y) p = F q := by rw [Function.comp_apply,hp]; rfl
    rw [← e] at dg
    exact dg.comp p (L.differentiableAt.comp p cy)
  have near : K ∘ H =ᶠ[𝓝 p] Y := by
    have tend : Tendsto Y (𝓝 p) (𝓝 (K q)) := hp ▸ cy.continuousAt.tendsto
    filter_upwards [tend.eventually (o.patch (s := {y | G (F y) = y}) left)] with u hu
    obtain ⟨y,hy,ey⟩ := hu (eq (mem_range_self u))
    change K (G (L (Y u))) = Y u
    change K y = Y u at ey
    rw [← ey,show G (L (K y)) = y from hy]
  exact ⟨H,dh,near⟩

theorem shell_lift_angle {H : ℝ → Plane} {p : ℝ} (d : DifferentiableAt ℝ H p)
    (zero : ∀ᶠ y in 𝓝 p, torusMap A b (H y) 1 = 0)
    (dom : range (torusMap A b) ⊆ domain) : (deriv H p).2 = 0 := by
  have s : ∀ᶠ y in 𝓝 p, sin (H y).2 = 0 := by
    filter_upwards [zero] with y hy
    have ne : A (H y).1 (H y).2 ≠ 0 := by
      intro bad
      have c : 0 < r2 (torusMap A b (H y)) := dom (mem_range_self _)
      simp [r2,torusMap,cylPoint,bad] at c
    exact (mul_eq_zero.mp (show A (H y).1 (H y).2 * sin (H y).2 = 0 from hy)).resolve_left ne
  have c : cos (H p).2 ≠ 0 := by
    intro h
    simpa [s.self_of_nhds,h] using sin_sq_add_cos_sq (H p).2
  have l : HasDerivAt (fun t => (H t).2) (deriv H p).2 p := d.hasDerivAt.snd
  have e := l.sin.unique ((hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq s)
  exact (mul_eq_zero.mp e).resolve_left c

end PlasmaLean.Circular.Construction.Flow.Persist
