/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSlipPath
public import PlasmaLean.Design.CircularWallPushField
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-! # A smooth material path and its velocity gradient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

variable {Φ : ℝ → Space ≃ₜ Space} {Z B : Space → Space} {x : Space}

/-- Joint regularity of the inverse at the initial slice follows from
the forward regularity. The space-time differential is triangular. -/
theorem material_inverse (e : Φ 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2)) (x : Space) :
    ContDiffAt ℝ 2 (fun p : ℝ × Space => (Φ p.1).symm p.2) (0, x) := by
  let F := fun p : ℝ × Space => (p.1, Φ p.1 p.2)
  let G := fun p : ℝ × Space => (p.1, (Φ p.1).symm p.2)
  have gf : Function.LeftInverse G F := by
    intro q
    simp [F, G]
  have cf : ContDiff ℝ 2 F := contDiff_fst.prodMk c
  let J := fderiv ℝ F (0, x)
  have j : HasFDerivAt F J (0, x) := (cf.differentiable (by norm_num) _).hasFDerivAt
  have jt : (ContinuousLinearMap.fst ℝ ℝ Space).comp J =
      ContinuousLinearMap.fst ℝ ℝ Space := j.fst.unique hasFDerivAt_fst
  have jx : J.comp (ContinuousLinearMap.inr ℝ ℝ Space) =
      ContinuousLinearMap.inr ℝ ℝ Space := by
    have h := j.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)
    have f : F ∘ (fun y : Space => ((0 : ℝ), y)) = fun y => (0, y) := by
      funext y
      simp [F, e]
    rw [f] at h
    exact h.unique (hasFDerivAt_prodMk_right 0 x)
  have inj : J.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t, y⟩ h
    change J (t, y) = 0 at h
    have z := DFunLike.congr_fun jt (t, y)
    rw [ContinuousLinearMap.comp_apply, h, map_zero] at z
    change (0 : ℝ) = t at z
    subst t
    exact (DFunLike.congr_fun jx y).symm.trans h
  let L := ContinuousLinearEquiv.ofBijective J inj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp inj)))
  have h : HasFDerivAt F (L : (ℝ × Space) →L[ℝ] (ℝ × Space)) (0, x) := j
  have cf' : ContDiffAt ℝ 2 F (0, x) := cf.contDiffAt
  have cg : ContDiffAt ℝ 2 G (F (0, x)) := by
    refine (cf'.to_localInverse h (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [(cf'.hasStrictFDerivAt h (by norm_num)).eventually_right_inverse] with y hy
    exact (congrArg G hy).symm.trans (gf _)
  rw [show F (0, x) = (0, x) by simp [F, e]] at cg
  exact cg.snd

/-- Differentiate the spatial Jacobian in time. The joint second derivative
commutes the space and time directions, so only local velocity data are needed. -/
theorem material_jac_rate (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => Φ s y) (Z y) 0) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) x) (fderiv ℝ Z x) 0 := by
  let F := fun p : ℝ × Space => Φ p.1 p.2
  let A := fderiv ℝ F
  have ca : ContDiff ℝ 1 A := c.fderiv_right (by norm_num)
  have da := (ca.differentiable one_ne_zero (0, x)).hasFDerivAt
  have dx (t : ℝ) : fderiv ℝ (Φ t) x = (A (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    ((c.differentiable (by norm_num) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  have dz : Z =ᶠ[𝓝 x] fun y => A (0, y) (1, 0) := by
    filter_upwards [d] with y hy
    exact hy.unique ((c.differentiable (by norm_num) (0, y)).hasFDerivAt.comp_hasDerivAt
      (l := F) (f := fun t => (t, y)) 0 ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ y)))
  have e : fderiv ℝ Z x =
      (fderiv ℝ A (0, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
    refine dz.fderiv_eq.trans (((da.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)).clm_apply
      (hasFDerivAt_const (1, (0 : Space)) x)).fderiv.trans ?_)
    apply ContinuousLinearMap.ext
    intro y
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.inr_apply, zero_apply, map_zero, zero_add]
    exact ((c.contDiffAt (x := (0, x))).isSymmSndFDerivAt (by simp)) (0, y) (1, 0)
  have a : HasDerivAt (fun t => A (t, x)) (fderiv ℝ A (0, x) (1, 0)) 0 :=
    da.comp_hasDerivAt (f := fun t => (t, x)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))
  simp_rw [dx, e]
  simpa only [ContinuousLinearMap.comp_zero, add_zero] using
    a.clm_comp (hasDerivAt_const 0 (ContinuousLinearMap.inr ℝ ℝ Space))

/-- Jacobi's formula at the identity gives the initial rate of the volume element. -/
theorem material_det_rate (e : Φ 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => Φ s y) (Z y) 0) :
    HasDerivAt (fun t => (fderiv ℝ (Φ t) x).det) (fieldDiv Z x) 0 := by
  have id : (1 : Space →L[ℝ] Space) = fderiv ℝ (Φ 0) x := by
    rw [e]
    exact (fderiv_id (𝕜 := ℝ) (x := x)).symm
  have tr : TauCeti.traceCLM ℝ Space (fderiv ℝ Z x) = fieldDiv Z x := by
    rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_matrix_trace ℝ
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp [fieldDiv, divOp, Matrix.trace, LinearMap.toMatrix_apply]
  rw [← tr]
  exact ContinuousLinearMap.hasFDerivAt_det_one.comp_hasDerivAt_of_eq 0
    (material_jac_rate c d) id

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
