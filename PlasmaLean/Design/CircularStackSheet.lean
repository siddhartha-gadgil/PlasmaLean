/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumPressure

/-! # Divergence of a sheet from a closed tangential trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical
open CurvedFace Design.RationalStellarator

theorem cell_closed {A : AnglePoint → AnglePoint →L[ℝ] ℝ}
    (ca : ContDiff ℝ 1 A) (pa : ∀ v, SmoothBoundary.Periodic (fun q => A q v))
    (symm : ∀ q u v, fderiv ℝ A q u v = fderiv ℝ A q v u)
    {g : AnglePoint → ℝ} (cg : ContDiff ℝ 1 g) (pg : SmoothBoundary.Periodic g) :
    (∫ q, A q (1,0) * fderiv ℝ g q (0,1) - A q (0,1) * fderiv ℝ g q (1,0)
      ∂cellMeasure) = 0 := by
  let b := fun (t : ℝ) q => A q (t,1)
  have cb (t) : ContDiff ℝ 1 (b t) := ca.clm_apply contDiff_const
  have cd (t) : Continuous (SmoothBoundary.along t g) :=
    (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have da (t s : ℝ) (q) :
      SmoothBoundary.along t (b s) q = fderiv ℝ A q (t,1) (s,1) := by
    have e := ((ca.differentiable one_ne_zero q).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (s,1) q)).fderiv
    unfold along b
    rw [e]
    simp
  have ee : SmoothBoundary.along 0 (b 1) = SmoothBoundary.along 1 (b 0) := by
    funext q
    rw [da,da,symm]
  have e (s t) : (∫ q, (b s * SmoothBoundary.along t g) q ∂cellMeasure) =
      -cell (SmoothBoundary.along t (b s) * g) := by
    rw [← cell_eq ((cb s).continuous.mul (cd t))]
    exact parts (cb s) (pa _) cg pg t
  have split (q) : A q (1,0) * fderiv ℝ g q (0,1) - A q (0,1) * fderiv ℝ g q (1,0) =
      (b 1 * SmoothBoundary.along 0 g) q - (b 0 * SmoothBoundary.along 1 g) q := by
    simp only [Pi.mul_apply,b,along,show ((1,1):AnglePoint) = (1,0)+(0,1) by simp,map_add]
    ring
  simp_rw [split]
  rw [integral_sub (cell_integrable ((cb 1).continuous.mul (cd 0)))
    (cell_integrable ((cb 0).continuous.mul (cd 1))),e,e,ee,sub_self]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
