/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCutGradient
public import PlasmaLean.Design.CircularWallTubeExtension
public import PlasmaLean.Design.CircularWallInwardCutoff

/-! # Localized extension of periodic tests to a physical collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace

theorem compact_probe (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (χ : Space → ℝ) (M : ℝ), 0 < M → ContDiff ℝ 2 χ →
    (∀ x, |χ x| ≤ M ∧ ‖fderiv ℝ χ x‖ ≤ M) →
    (∀ x ∈ range i.toTestFace.map, χ =ᶠ[𝓝 x] fun _ => 1) →
    ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 2 (Function.uncurry F) →
    (∀ r, FacePeriodic (F r)) → ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    ∃ A : Space → Space, Continuous A ∧ ClosedTest univ A ∧
      (∀ x ∉ tsupport χ, A x = 0) ∧
      (∀ q w, inner ℝ (fderiv ℝ i.toTestFace.map q w) (A (i.toTestFace.map q)) =
        L (fderiv ℝ (F 0) q w)) ∧
      ∀ p : BoxPoint, |p.1| < d → p.2 ∈ angularCell →
        ‖A (i.tube p)‖^2 ≤ 2*M^2*(C^2+1) * (‖fderiv ℝ (Function.uncurry F) p‖^2 + ‖F p.1 p.2‖^2) := by
  obtain ⟨a,pa,ext⟩ := i.tube_extension
  obtain ⟨b,C,pb,pc,co⟩ := i.tube_coercive
  refine ⟨min a b,C,lt_min pa pb,pc,?_⟩
  intro χ M pm cc bd one F cf per L le
  have desc (r) : i.Descends (L ∘ F r) := i.descends
    (fun x y => congrArg L ((per r).1 x y)) (fun x y => congrArg L ((per r).2 x y))
  obtain ⟨f,c,eq⟩ := ext _ (L.contDiff.comp cf) desc
  obtain ⟨cg,z⟩ := gradient_test (cc.mul c)
  refine ⟨_root_.gradient (χ * f),cg.continuous,⟨univ,isOpen_univ,subset_univ _,cg.contDiffOn,
    fun x _ => z x⟩,fun _ off => cut_zero c cc off,?_,?_⟩
  · intro q w
    have e : f ∘ i.toTestFace.map = L ∘ F 0 := by
      funext p
      simpa [tube,ray] using eq 0 (by simpa using pa) p
    have d := congrArg (fun g => fderiv ℝ g q) e
    have c0 : ContDiff ℝ 2 (F 0) := cf.comp (contDiff_const.prodMk contDiff_id)
    rw [fderiv_comp q (c.differentiable (by norm_num) _) (show DifferentiableAt ℝ i.toTestFace.map q from
        (i.ak q trivial).differentiableAt),
      fderiv_comp q L.differentiableAt (c0.differentiable (by norm_num) _),
      L.hasFDerivAt.fderiv] at d
    rw [cut_one c cc (one _ (mem_range_self q)),real_inner_comm,inner_gradient_left]
    exact DFunLike.congr_fun d w
  intro p hp hq
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hp
  have e : f ∘ i.tube =ᶠ[𝓝 p] L ∘ Function.uncurry F := by
    filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds ha)] with x hx
    exact eq x.1 hx x.2
  have scalar : ‖f (i.tube p)‖ ≤ ‖F p.1 p.2‖ := by
    rw [show f (i.tube p) = L (F p.1 p.2) from eq p.1 ha p.2]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) le)
  have grad : ‖_root_.gradient f (i.tube p)‖ ≤ C * ‖fderiv ℝ (Function.uncurry F) p‖ := by
    apply (pull_gradient (i.tube_analytic i.normal_analytic p trivial).differentiableAt
      (c.differentiable (by norm_num) _) (co p.1 hb p.2 hq)).trans
    apply mul_le_mul_of_nonneg_left _ pc.le
    rw [e.fderiv_eq,fderiv_comp p L.differentiableAt (cf.differentiable (by norm_num) _),
      L.hasFDerivAt.fderiv]
    exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) le)
  apply (cut_gradient c cc pm bd _).trans
  rw [mul_assoc (2*M^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) grad 2)
    (pow_le_pow_left₀ (norm_nonneg _) scalar 2)).trans
  rw [mul_pow]
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg ‖F p.1 p.2‖)]

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
