/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSquareParts
public import PlasmaLean.Design.CircularMovingGraphRelColumnEntropyDerivative

/-! # Diagonal differentiation of the two-point entropy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

def pairedAngular (F : Y × Y → ℝ) (x : Y × Y) :=
  ∑ i, pairedRotation i (pairedRotation i F) x

def increment (η : ℝ) (U : Y → ℝ) (x : Y × Y) := (U x.2 - U x.1) / η

variable {F G : Y × Y → ℝ} {U R : Y → ℝ} (i : Fin 3)

theorem paired_mul (c : Differentiable ℝ F) (d : Differentiable ℝ G) (x : Y × Y) :
    pairedRotation i (fun y => F y * G y) x =
    pairedRotation i F x * G x + F x * pairedRotation i G x := by
  unfold pairedRotation
  erw [fderiv_mul (c x) (d x)]
  simp [mul_comm,add_comm]

theorem paired_sub_div (η : ℝ) (c : Differentiable ℝ F) (d : Differentiable ℝ G)
    (x : Y × Y) :
    pairedRotation i (fun y => (F y - G y) / η) x =
      (pairedRotation i F x - pairedRotation i G x) / η := by
  unfold pairedRotation
  simp_rw [div_eq_inv_mul]
  erw [(((c x).hasFDerivAt.sub (d x).hasFDerivAt).const_mul η⁻¹).fderiv]
  simp

theorem paired_fst (u : Differentiable ℝ U) (x : Y × Y) :
    pairedRotation i (fun y => U y.1) x = rotation i U x.1 := by
  unfold pairedRotation
  erw [((u x.1).hasFDerivAt.comp x (hasFDerivAt_fst ..)).fderiv]
  rfl

theorem paired_snd (u : Differentiable ℝ U) (x : Y × Y) :
    pairedRotation i (fun y => U y.2) x = rotation i U x.2 := by
  unfold pairedRotation
  erw [((u x.2).hasFDerivAt.comp x (hasFDerivAt_snd ..)).fderiv]
  rfl

theorem increment_smooth (η : ℝ) (u : ContDiff ℝ ∞ U) : ContDiff ℝ ∞ (increment η U) :=
  ((u.comp contDiff_snd).sub (u.comp contDiff_fst)).div_const η

theorem paired_increment (η : ℝ) (u : Differentiable ℝ U) (x : Y × Y) :
    pairedRotation i (increment η U) x = (rotation i U x.2 - rotation i U x.1) / η := by
  unfold increment
  erw [paired_sub_div i η (u.comp differentiable_snd) (u.comp differentiable_fst),
    paired_fst i u,paired_snd i u]

theorem paired_radial {ψ : ℝ → ℝ → ℝ} {a : ℝ} (c : ContDiff ℝ ∞ R) (h : SpinFree R)
    (d : Differentiable ℝ F) (x : Y × Y)
    (s : ContDiffAt ℝ ∞ (Function.uncurry ψ) (R x.1,F x))
    (v : HasDerivAt (ψ (R x.1)) a (F x)) :
    pairedRotation i (fun y => ψ (R y.1) (F y)) x = a * pairedRotation i F x := by
  rw [← paired_chain i (d x) v]
  have l := (s.differentiableAt (by simp)).hasFDerivAt
  have t := (d x).hasFDerivAt
  have j := (c.differentiable (by simp)).comp (differentiable_fst (E:=Y) (F:=Y))
  have z := paired_fst i (c.differentiable (by simp)) x
  rw [h.zero (c.of_le (by simp))] at z
  unfold pairedRotation at *
  erw [(l.comp x ((j x).hasFDerivAt.prodMk t)).fderiv,
    (l.comp x ((hasFDerivAt_const (R x.1) x).prodMk t)).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply]
  erw [z]
  rfl

theorem paired_radial_smooth {ψ : ℝ → ℝ → ℝ} (c : ContDiff ℝ ∞ R)
    (d : ContDiff ℝ ∞ F) (p : ∀ y, 0 < R y)
    (s : ∀ {r}, 0 < r → ∀ d, ContDiffAt ℝ ∞ (Function.uncurry ψ) (r,d)) :
    ContDiff ℝ ∞ (fun y => ψ (R y.1) (F y)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (s (p x.1) (F x)).comp (g:=Function.uncurry ψ) x (((c.comp contDiff_fst).prodMk d).contDiffAt)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
