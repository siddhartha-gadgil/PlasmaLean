/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedKernel
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateScale
public import PlasmaLean.Design.CircularMovingGraphRelColumnConvectionRate

/-! # Covariance of differentiated angular probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped RealInnerProductSpace ContDiff
open AngleTest Rel.Kernel

variable {k : Y → ℝ} {a b : ℝ}

theorem shifted_spin (c : ContDiff ℝ ∞ k) (j : Fin 3) (x y : Y) :
    rotation j (fun z => k (z-y)) x = fderiv ℝ k (x-y) (tangent j x) := by
  unfold rotation
  erw [(((c.differentiable (by simp)) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).sub (hasFDerivAt_const y x))).fderiv]
  simp

theorem spin_covariance (c : ContDiff ℝ ∞ k) (s : SpinFree k) (j : Fin 3) (x y : Y) :
    rotation j (fun u => rotation j (fun z => k (z-u)) x) y =
      -rotation j (rotation j (fun z => k (z-y))) x := by
  have eq : rotation j (fun z => k (z-y)) =
      fun u => fderiv ℝ k (u-y) (tangent j y) := by
    funext u
    have e := s.zero (c.of_le (by simp)) j (u-y)
    rw [rotation,tangent_sub,map_sub,sub_eq_zero] at e
    rw [shifted_spin c,e]
  simp_rw [show ∀ u, rotation j (fun z => k (z-u)) x =
    fderiv ℝ k (x-u) (tangent j x) from shifted_spin c j x]
  rw [eq]
  have d := ((c.fderiv_right (m:=1) (by simp)).differentiable one_ne_zero (x-y)).hasFDerivAt
  have a := (d.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id (𝕜:=ℝ) y))).clm_apply
    (hasFDerivAt_const (tangent j x) y)
  have b := (d.comp x ((hasFDerivAt_id (𝕜:=ℝ) x).sub (hasFDerivAt_const y x))).clm_apply
    (hasFDerivAt_const (tangent j y) x)
  unfold rotation
  erw [a.fderiv,b.fderiv]
  simp
  exact (c.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

def spinProbe (a b : ℝ) (j : Fin 3) (x y : Y) :=
  rotation j (fun z => rectangle a b (z-y)) x

def rateProbe (α a b : ℝ) (j : Fin 3) (x y : Y) :=
  softRate α b y.2 * spinProbe a b j x y

theorem spinProbe_rotation (a b : ℝ) (j : Fin 3) (x y : Y) :
    rotation j (spinProbe a b j x) y =
      -rotation j (rotation j (fun z => rectangle a b (z-y))) x :=
  spin_covariance (rectangle_smooth _ _) (rectangle_radial _ _) j x y

theorem spinProbe_smooth (a b : ℝ) (j : Fin 3) (x : Y) :
    ContDiff ℝ ∞ (spinProbe a b j x) := by
  unfold spinProbe
  simp_rw [shifted_spin (rectangle_smooth _ _)]
  exact (((rectangle_smooth a b).fderiv_right (by simp)).comp
    (contDiff_const.sub contDiff_id)).clm_apply contDiff_const

theorem rateProbe_smooth (α a b : ℝ) (j : Fin 3) (x : Y) :
    ContDiff ℝ ∞ (rateProbe α a b j x) :=
  ((softRate_smooth _ _).comp contDiff_snd).mul (spinProbe_smooth _ _ _ _)

theorem rateProbe_rotation (α a b : ℝ) (j : Fin 3) (x y : Y) :
    rotation j (rateProbe α a b j x) y =
      softRate α b y.2 * (-rotation j (rotation j (fun z => rectangle a b (z-y))) x) := by
  let N : Y → ℝ := fun u => softRate α b u.2
  have c : ContDiff ℝ ∞ N := (softRate_smooth _ _).comp contDiff_snd
  have s : SpinFree N := fun _ p q h => softRate_radial α b p q h
  have e := s.zero (c.of_le (by simp)) j y
  have h := ((c.differentiable (by simp) y).hasFDerivAt.mul
    ((spinProbe_smooth a b j x).differentiable (by simp) y).hasFDerivAt).fderiv
  rw [← spinProbe_rotation]
  unfold rotation at *
  erw [h]
  simp [e,N]

theorem spinProbe_support (pa : 0 < a) (pb : 0 < b) (j : Fin 3) (x : Y) :
    tsupport (spinProbe a b j x) ⊆ closedBall x (max a b) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have m : x-y ∈ tsupport (rectangle a b) := by
    by_contra h
    apply hy
    rw [spinProbe,shifted_spin (rectangle_smooth _ _),fderiv_of_notMem_tsupport ℝ h]
    rfl
  obtain ⟨i,l⟩ := Translate.rectangle_tsupport pa pb m
  rw [mem_closedBall,dist_comm,dist_eq_norm_sub,Prod.norm_def]
  exact max_le_max (mem_closedBall_zero_iff.mp i) (mem_closedBall_zero_iff.mp l)

theorem rateProbe_support (α : ℝ) (pa : 0 < a) (pb : 0 < b) (j : Fin 3) (x : Y) :
    tsupport (rateProbe α a b j x) ⊆ closedBall x (max a b) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  exact spinProbe_support pa pb j x (subset_tsupport _ (show spinProbe a b j x y ≠ 0 from
    fun h => hy (by rw [rateProbe,h,mul_zero])))

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
