/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCurrents

/-! # Pullback of curl under a moving graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

def covector (Φ A : Space → Space) (x : Space) :=
  (fderiv ℝ Φ x).adjoint (A (Φ x))

variable {Φ A : Space → Space}

theorem covector_smooth {n : ℕ} (p : ContDiff ℝ (n+1) Φ) (a : ContDiff ℝ n A) :
    ContDiff ℝ n (covector Φ A) := by
  have d := p.fderiv_right (m := n) le_rfl
  exact (ContinuousLinearMap.adjoint.contDiff.comp d).clm_apply
    (a.comp (p.of_le (by simp)))

theorem covector_diff (p : ContDiff ℝ 2 Φ) (a : ContDiff ℝ 1 A) (x u v : Space) :
    ⟪fderiv ℝ (covector Φ A) x u,v⟫ =
    ⟪fderiv ℝ A (Φ x) (fderiv ℝ Φ x u),fderiv ℝ Φ x v⟫ +
    ⟪A (Φ x),fderiv ℝ (fderiv ℝ Φ) x u v⟫ := by
  have d := ((covector_smooth (n := 1) p a).differentiable one_ne_zero x).hasFDerivAt
  have e := ((p.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have f := (a.differentiable one_ne_zero (Φ x)).hasFDerivAt.comp x
    (p.differentiable (by norm_num) x).hasFDerivAt
  have l := d.inner ℝ (hasFDerivAt_const v x)
  have r := f.inner ℝ (e.clm_apply (hasFDerivAt_const v x))
  have eq : (fun y => ⟪covector Φ A y,v⟫) = (fun y => ⟪(A ∘ Φ) y,fderiv ℝ Φ y v⟫) := by
    ext y
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [eq] at l
  simpa [add_comm] using DFunLike.congr_fun (l.unique r) u

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = inner ℝ (cross (A (coordVec 0)) (A (coordVec 1))) (A (coordVec 2)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_transform (L : Space →L[ℝ] Space) (u v w : Space) :
    ⟪cross (L u) (L v), L w⟫ = L.det * ⟪cross u v,w⟫ := by
  let B : Space →L[ℝ] Space :=
    (EuclideanSpace.proj 0).smulRight u + (EuclideanSpace.proj 1).smulRight v +
    (EuclideanSpace.proj 2).smulRight w
  have h : (L.comp B).det = L.det * B.det := by
    exact LinearMap.det_comp L.toLinearMap B.toLinearMap
  rw [det_triple,det_triple B] at h
  simpa [B,coordVec] using h

private theorem clm_eq_sum (L : Space →L[ℝ] Space) (w : Space) :
    L w = w 0 • L (coordVec 0) + w 1 • L (coordVec 1) + w 2 • L (coordVec 2) := by
  have hw : w = w 0 • coordVec 0 + w 1 • coordVec 1 + w 2 • coordVec 2 := by
    ext i
    fin_cases i <;> simp [coordVec]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul]

/-- The antisymmetric part of a linear map is its curl: `⟪L u, v⟫ − ⟪L v, u⟫ = ⟪curl L, u × v⟫`.
-/
private theorem inner_sub_inner_eq_curlOp (L : Space →L[ℝ] Space) (u v : Space) :
    ⟪L u, v⟫ - ⟪L v, u⟫ = ⟪curlOp L, cross u v⟫ := by
  rw [clm_eq_sum L u, clm_eq_sum L v]
  simp only [curlOp, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, cross_apply,
    Matrix.cons_val]
  ring


theorem curl_covector (p : ContDiff ℝ 2 Φ) (a : ContDiff ℝ 1 A) (x : Space)
    (inv : (fderiv ℝ Φ x).IsInvertible) :
    fieldCurl (covector Φ A) x =
      (fderiv ℝ Φ x).det • (fderiv ℝ Φ x).inverse (fieldCurl A (Φ x)) := by
  have pair (u v : Space) :
      ⟪fieldCurl (covector Φ A) x,cross u v⟫ =
      ⟪(fderiv ℝ Φ x).det • (fderiv ℝ Φ x).inverse (fieldCurl A (Φ x)),cross u v⟫ := by
    rw [real_inner_smul_left]
    have e := det_transform (fderiv ℝ Φ x) u v ((fderiv ℝ Φ x).inverse (fieldCurl A (Φ x)))
    rw [inv.self_apply_inverse,real_inner_comm,real_inner_comm _ (cross u v)] at e
    rw [← e,fieldCurl,fieldCurl,← inner_sub_inner_eq_curlOp,← inner_sub_inner_eq_curlOp,
      covector_diff p a,covector_diff p a,(p.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq u v]
    ring
  ext i
  fin_cases i
  · simpa [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three,coordVec] using
      pair (coordVec 1) (coordVec 2)
  · simpa [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three,coordVec] using
      pair (coordVec 2) (coordVec 0)
  · simpa [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three,coordVec] using
      pair (coordVec 0) (coordVec 1)

def transported (Ψ : Space ≃ₜ Space) (v : Space → Space) (y : Space) :=
  (fderiv ℝ Ψ (Ψ.symm y)).inverse.adjoint (v (Ψ.symm y))

theorem curl_transport {Ψ : Space ≃ₜ Space} (p : ContDiff ℝ 2 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (pos : ∀ x, 0 < (fderiv ℝ Ψ x).det) {U : Set Space} (mu : MeasurableSet U)
    (a : ContDiff ℝ 1 A) (v : Space → Space) :
    (∫ y in Ψ '' U, ⟪fieldCurl A y,transported Ψ v y⟫) =
    ∫ x in U, ⟪fieldCurl (covector Ψ A) x,v x⟫ := by
  have d (x) (_ : x ∈ U) : HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) U x :=
    (p.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume mu d Ψ.injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [curl_covector p a x (inv x),real_inner_smul_left,smul_eq_mul,abs_of_pos (pos x),
    transported,Ψ.symm_apply_apply,ContinuousLinearMap.adjoint_inner_right]

theorem covector_compact (Ψ : Space ≃ₜ Space) (k : HasCompactSupport A) :
    HasCompactSupport (covector Ψ A) := by
  apply (k.comp_homeomorph Ψ).mono
  intro x h
  exact fun e => h (by simp [covector,show A (Ψ x) = 0 from e])

theorem CurrentTraces.transport {i o : CurvedFace} {m : ℕ}
    {a : gradientSpace (core i.R i.z)} {b : gradientSpace (core o.R o.z \ core i.R i.z)}
    {c : gradientSpace (core o.R o.z)ᶜ} (r : CurrentTraces i o m a b c)
    (mi : MeasurableSet (core i.R i.z)) (mo : MeasurableSet (core o.R o.z))
    {Ψ : Space ≃ₜ Space} (p : ContDiff ℝ 3 Ψ)
    (inv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (pos : ∀ x, 0 < (fderiv ℝ Ψ x).det) :
    ∃ (J₁ J₂ : BoundaryCurrent m i) (J₃ J₄ : BoundaryCurrent m o),
      ∀ A : Space → Space, ContDiff ℝ 2 A → HasCompactSupport A →
        (∫ x in Ψ '' core i.R i.z, ⟪fieldCurl A x,transported Ψ a.val x⟫) =
          -J₁.pair (covector Ψ A) ∧
        (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), ⟪fieldCurl A x,transported Ψ b.val x⟫) =
          J₂.pair (covector Ψ A) - J₃.pair (covector Ψ A) ∧
        (∫ x in Ψ '' (core o.R o.z)ᶜ, ⟪fieldCurl A x,transported Ψ c.val x⟫) =
          J₄.pair (covector Ψ A) := by
  obtain ⟨J₁,J₂,J₃,J₄,h⟩ := r
  refine ⟨J₁,J₂,J₃,J₄,fun A ca ka => ?_⟩
  have eq {U : Set Space} (mu : MeasurableSet U) := curl_transport (p.of_le (by norm_num)) inv pos mu (A := A)
  have da : ContDiff ℝ 1 A := ca.of_le (by norm_num)
  rw [eq mi da,eq (mo.diff mi) da,eq mo.compl da]
  exact h _ (covector_smooth (n := 2) p ca) (covector_compact Ψ ka)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
