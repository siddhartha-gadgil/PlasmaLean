/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianHalf
public import PlasmaLean.Design.CircularMovingGraphWallL2Flux
public import PlasmaLean.Design.CircularMovingGraphWallL2Inverse
public import PlasmaLean.Design.CircularMovingGraphWallGap

/-! # A single azimuth test on a fixed collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

/-- The collar need only be compact, contain the sheet and avoid the axis.
Its interior and the shells may otherwise have arbitrary shapes. -/
structure Collar (i : CurvedFace) (N : Set Space) : Prop where
  compact : IsCompact N
  sub : range i.toTestFace.map ⊆ N
  away : ∀ x ∈ N, 0 < x 0 ^ 2 + x 1 ^ 2

variable {i : CurvedFace} {N : Set Space}

theorem Collar.clock (h : Collar i N) :
    ∃ A, ClosedTest N A ∧ ∀ q, ⟪i.Y (i.toTestFace.map q), A (i.toTestFace.map q)⟫ = i.speed q := by
  let a := fun x : Space => x 0
  let b := fun x : Space => x 1
  have ca : ContDiff ℝ 2 a := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have cb : ContDiff ℝ 2 b := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  refine ⟨angularField a b,angular_closed ca cb h.away,?_⟩
  intro q
  let v : Plane := i.speed q • (i.ω,1)
  let R : Plane → ℝ := fun z => i.R z.1 z.2
  have k : HasFDerivAt i.toTestFace.map (fderiv ℝ i.toTestFace.map q) q :=
    (i.ak q trivial).differentiableAt.hasFDerivAt
  have da := (ca.differentiable (by norm_num) _).hasFDerivAt.comp q k
  have db := (cb.differentiable (by norm_num) _).hasFDerivAt.comp q k
  have dr : HasFDerivAt R (fderiv ℝ R q) q :=
    (i.emb.contDiff_R.differentiable (by norm_num) q).hasFDerivAt
  have ds : HasFDerivAt (fun z : Plane => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have x := DFunLike.congr_fun (da.unique (dr.mul ds.cos)) v
  have y := DFunLike.congr_fun (db.unique (dr.mul ds.sin)) v
  have vv : (ContinuousLinearMap.snd ℝ ℝ ℝ) v = i.speed q := by simp [v]
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,vv,
    smul_eq_mul] at x y
  have hp : 0 < a (i.toTestFace.map q)^2 + b (i.toTestFace.map q)^2 :=
    h.away _ (h.sub (mem_range_self q))
  rw [← i.vel q,real_inner_comm,angularField,real_inner_smul_left,inner_sub_left,
    real_inner_smul_left,real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    y,x,inv_mul_eq_iff_eq_mul₀ hp.ne']
  change R q * cos q.2 * _ - R q * sin q.2 * _ =
    ((R q * cos q.2)^2 + (R q * sin q.2)^2) * i.speed q
  ring

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
