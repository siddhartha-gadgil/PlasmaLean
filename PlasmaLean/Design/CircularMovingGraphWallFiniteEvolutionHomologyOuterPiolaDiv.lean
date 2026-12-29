/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterAffineRigidity

/-! # Piola divergence at a single regular point of a C² deformation -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


private theorem trace_formula {A C D B : Space →L[ℝ] Space}
    (i : A.IsInvertible) (e : A.comp C + B = D.comp A) :
    TauCeti.traceCLM ℝ Space (A.inverse.comp B) + divOp C = divOp D := by
  have j := congrArg (fun L : Space →L[ℝ] Space => A.inverse.comp L) e
  change A.inverse.comp (A.comp C + B) = A.inverse.comp (D.comp A) at j
  rw [ContinuousLinearMap.comp_add,← ContinuousLinearMap.comp_assoc,
    i.inverse_comp_self,ContinuousLinearMap.id_comp] at j
  rw [← trace_eq_div,← trace_eq_div,add_comm,← map_add,j,trace_cycle,
    ContinuousLinearMap.comp_assoc,i.self_comp_inverse,ContinuousLinearMap.comp_id]

theorem pull_div (a : Regular R) (p : 0 < Material.J R t x) (k : ContDiff ℝ 1 V) :
    ContDiffAt ℝ 1 (fluxPull (R t) V) x ∧
    fieldDiv (fluxPull (R t) V) x = Material.J R t x * fieldDiv V (R t x) := by
  let A := Material.F R t
  let B := Material.J R t
  let Y := fun y => (A y).inverse (V (R t y))
  have i := invertible p
  have c : ContDiff ℝ 2 (R t) := a.comp (contDiff_const.prodMk contDiff_id)
  have aa : ContDiff ℝ 1 A := (smooth_F a).comp (contDiff_const.prodMk contDiff_id)
  have bb : ContDiff ℝ 1 B := (smooth_J a).comp (contDiff_const.prodMk contDiff_id)
  have r : ContDiffAt ℝ 1 (fun y => (A y).inverse) x :=
    (i.contDiffAt_map_inverse (n:=1)).comp x aa.contDiffAt
  have y : ContDiffAt ℝ 1 Y x :=
    r.clm_apply (k.comp (c.of_le (by norm_num))).contDiffAt
  refine ⟨bb.contDiffAt.smul y,?_⟩
  have j : (fun y => A y (Y y)) =ᶠ[𝓝 x] V ∘ R t := by
    filter_upwards [bb.continuous.continuousAt.eventually (lt_mem_nhds p)] with z hz
    exact (invertible hz).self_apply_inverse _
  have d := j.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_clm_apply (aa.differentiable one_ne_zero x) (y.differentiableAt one_ne_zero),
    fderiv_comp x (k.differentiable one_ne_zero _) (c.differentiable (by norm_num) x)] at d
  have z : (fderiv ℝ A x).flip (Y x) = fderiv ℝ A x (Y x) := by
    ext1 w
    exact (c.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w _
  rw [z] at d
  have l := trace_formula i d
  have b := (ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one i.self_comp_inverse).comp x
    (aa.differentiable one_ne_zero x).hasFDerivAt
  have m : fderiv ℝ B x (Y x) =
      B x * TauCeti.traceCLM ℝ Space ((A x).inverse.comp (fderiv ℝ A x (Y x))) :=
    congrArg (fun L : Space →L[ℝ] ℝ => L (Y x)) b.fderiv
  change fieldDiv (fun y => B y • Y y) x = B x * fieldDiv V (R t x)
  rw [fieldDiv_smul (bb.differentiable one_ne_zero x) (y.differentiableAt one_ne_zero),
    QSRank.along,m,← mul_add,fieldDiv,fieldDiv]
  exact congrArg (B x * ·) l

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
