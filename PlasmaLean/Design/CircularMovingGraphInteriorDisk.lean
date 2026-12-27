/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorAction

/-! # Flux primitives on a filled section disk -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist

private theorem disk_primitive {ρ : Plane → ℝ} {r : ℝ}
    (a : AnalyticOnNhd ℝ ρ (ball 0 r)) {q : Plane} (m : q ∈ ball (0:Plane) r) :
    ContDiffAt ℝ 1 (primitive ρ 0) q ∧ fderiv ℝ (primitive ρ 0) q (0,1) = ρ q := by
  have inside (y : Plane) (hy : y ∈ ball (0:Plane) r) (s : ℝ) (hs : |s| ≤ |y.2|) :
      (y.1,s) ∈ ball (0:Plane) r := by
    simp only [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at hy ⊢
    exact ⟨hy.1,hs.trans_lt hy.2⟩
  let F (y : Plane) (t : ℝ) := ρ (y.1,y.2*t)
  have eq : primitive ρ 0 = fun y => y.2 * ∫ t in Ioc (0:ℝ) 1, F y t := by
    funext y
    simpa only [primitive,F,Pi.zero_apply,mul_zero,add_zero,mul_one,smul_eq_mul,
      intervalIntegral.integral_of_le zero_le_one] using
      (intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
        (fun t => ρ (y.1,t)) y.2 0).symm
  have reg : ContDiffOn ℝ 1 (Function.uncurry F) (ball 0 r ×ˢ Icc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have mem := inside y hy (y.2*t) (by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2)
    exact ((a _ mem).contDiffAt.comp (y,t)
      (f := fun p : Plane × ℝ => (p.1.1,p.1.2*p.2)) (by fun_prop)).contDiffWithinAt
  have hi := ContDiffOn.parametric_integral (μ := volume) (f := F) (𝕜 := ℝ)
    (n := 1) isOpen_ball isCompact_Icc Ioc_subset_Icc_self reg measure_Ioc_lt_top.ne
  have sm : ContDiffAt ℝ 1 (primitive ρ 0) q := by
    rw [eq]
    exact contDiffAt_snd.mul (hi.contDiffAt (isOpen_ball.mem_nhds m))
  refine ⟨sm,?_⟩
  let U := {t : ℝ | (q.1,t) ∈ ball (0:Plane) r}
  have ou : IsOpen U := isOpen_ball.preimage (continuous_const.prodMk continuous_id)
  have c : ContinuousOn (fun t => ρ (q.1,t)) U := by
    intro t ht
    exact ((a (q.1,t) ht).continuousAt.comp
      (f := fun t => (q.1,t)) (by fun_prop)).continuousWithinAt
  have sub : uIcc 0 q.2 ⊆ U := by
    intro t ht
    apply inside q m
    rcases mem_uIcc.mp ht with h|h
    · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _)
    · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _)
  have ft := intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable
    (c.stronglyMeasurableAtFilter ou q.2 m) (c.continuousAt (ou.mem_nhds m))
  have line : HasDerivAt (fun t : ℝ => (q.1,t)) ((0,1) : Plane) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df : HasFDerivAt (primitive ρ 0) (fderiv ℝ (primitive ρ 0) q) (q.1,q.2) :=
    (sm.differentiableAt one_ne_zero).hasFDerivAt
  exact (df.comp_hasDerivAt q.2 line).unique ft

/-- All orbits launched on a filled disk return inside a second section disk
on which the magnetic flux density is defined. -/
structure ReturnDisk (B : Space → Space) (a : ℝ) : Prop where
  pos : 0 < a
  returns : ∃ (V : Set Space) (b : ℝ), VacuumField V B ∧ a ≤ b ∧
    (∀ y ∈ ball (0:Plane) a, Travels V B (2*π) y ∧ back B (2*π) y ∈ ball 0 b) ∧
    (∀ y ∈ ball (0:Plane) b, point (0,y) ∈ V)

theorem ReturnDisk.potential {B : Space → Space} {a : ℝ} (h : ReturnDisk B a) (κ : ℝ) :
    ∃ A : Plane → ℝ,
      (∀ q ∈ ball (0:Plane) a, ContDiffAt ℝ 1 A q ∧
        fderiv ℝ A q (0,1) = κ * fluxWeight B q) ∧
      ∀ Y : ℝ → Plane, ContDiff ℝ 2 Y → Function.Periodic Y (2*π) →
        (∀ t, Y t ∈ ball (0:Plane) a) → action A (back B (2*π) ∘ Y) = action A Y := by
  obtain ⟨V,b,vac,le,tr,mem⟩ := h.returns
  let A := primitive (fun q => κ * fluxWeight B q) 0
  have sub : ball (0:Plane) a ⊆ ball 0 b := ball_subset_ball le
  have reg (q) (m : q ∈ ball (0:Plane) b) : ContDiffAt ℝ 1 A q ∧
      fderiv ℝ A q (0,1) = κ * fluxWeight B q :=
    disk_primitive (ρ := fun z => κ * fluxWeight B z)
      (fun y hy => analyticAt_const.mul (flux_analytic vac (mem _ hy))) m
  refine ⟨A,fun q m => reg _ (sub m),?_⟩
  intro Y cy py my
  apply cartesian_action (convex_ball (0:Plane) a) (mem_ball_self h.pos) _ _ _ cy py my
  · intro q m
    exact (weighted_return vac (tr q m).1).1.contDiffAt
  · rintro q (m|⟨x,hx,rfl⟩)
    · exact (reg q (sub m)).1
    · exact (reg _ (tr x hx).2).1
  · intro q m
    rw [(reg _ (tr q m).2).2,(reg _ (sub m)).2,mul_assoc,(weighted_return vac (tr q m).1).2]

end Persist
end PlasmaLean.Circular.Construction.Flow
