/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdvectionRate

/-! # Invariance of closed-form pairings along a material path -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {D : Set Space} {B A : Space → Space} {T : Space ≃ₜ Space}

namespace MaterialPath

variable {L X : Space → Space} {P : ℝ × Space → Space}
    {K : Set Space} {Φ : ℝ → Space ≃ₜ Space}

/-- Use the spatial primitive only where the test is closed. A smooth
extension is used for differentiation across the boundary. -/
theorem invariant (s : Side D B) (no : NoThrough D K B)
    (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X)
    (same : EqOn X B D)
    (z : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl L (P (t,x)) = 0) :
    (∫ x in D, work P L X (1,x)) = ∫ x in D, work P L X (0,x) := by
  let F := fun t x => work P L X (t,x)
  let G := fun t x => fderiv ℝ (work P L X) (t,x) (1,0)
  obtain ⟨cw,cp⟩ := work_reg c a b
  have g : Continuous (Function.uncurry G) :=
    (cw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) s.cp.measure_lt_top⟩
  have i : Continuous (F 0) := cw.continuous.comp (continuous_const.prodMk continuous_id)
  have supp : ∀ᵐ x ∂volume.restrict D, x ∈ closure D :=
    (ae_restrict_mem s.md).mono fun _ hx => subset_closure hx
  refine (Persist.weak_transport (F := F) (G := G) s.cp supp g.continuousOn ?_ ?_
    (side_int s i.continuousOn)).2
  · intro x _ t _
    exact ((cw.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  intro t ht
  have cf : ContDiff ℝ 1 (fun y => potential P L (t,y)) :=
    cp.comp (contDiff_const.prodMk contDiff_id)
  refine (setIntegral_congr_fun s.md ?_).trans (no _ (fun _ _ => cf.contDiffAt))
  intro x hx
  exact (spatial_rate c a b t x (z t ht x hx)).trans (by rw [same hx])

/-- The determinant cancels on pushing forward the vector field and
pulling back the test. -/
theorem pull (s : Side D B) (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2))
    (e : EqOn L A D) (d : EqOn X B D) (t : ℝ) (m : Φ t '' D = D)
    (pos : ∀ x ∈ closure D, 0 < (fderiv ℝ (Φ t) x).det) :
    (∫ x in D, ⟪pushField (Φ t) B x,A x⟫) =
      ∫ x in D, work (fun p : ℝ × Space => Φ p.1 p.2) L X (t,x) := by
  let P := fun p : ℝ × Space => Φ p.1 p.2
  have dt (x : Space) : HasFDerivAt (Φ t)
      ((fderiv ℝ P (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    ((c.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x))
  have deriv (x : Space) (_ : x ∈ D) :=
    (dt x).differentiableAt.hasFDerivAt.hasFDerivWithinAt (s := D)
  conv_lhs => rw [← m]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume s.md deriv (Φ t).injective.injOn]
  apply setIntegral_congr_fun s.md
  intro x hx
  have h : Φ t x ∈ D := m ▸ mem_image_of_mem (Φ t) hx
  change |(fderiv ℝ (Φ t) x).det| • ⟪pushField (Φ t) B (Φ t x),A (Φ t x)⟫ =
    ⟪L (Φ t x), fderiv ℝ P (t,x) (0,X x)⟫
  rw [smul_eq_mul,← real_inner_smul_left,push_law B
    (fun y hy => (pos y (subset_closure hy)).ne') x hx,(dt x).fderiv,e h,d hx,real_inner_comm]
  rfl

end MaterialPath

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
