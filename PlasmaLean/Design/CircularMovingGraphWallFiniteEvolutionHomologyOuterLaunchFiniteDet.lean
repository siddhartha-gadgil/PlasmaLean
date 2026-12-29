/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional

/-! # Rank-one determinant update for the transverse derivative -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip



theorem rank_one_det (y n : Space) :
    (ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ y n).det =
      1 + ⟪n,y⟫ := by
  let U := (ContinuousLinearMap.toSpanSingleton ℝ y).toLinearMap
  let V := (innerSL ℝ n).toLinearMap
  let b := Module.finBasis ℝ Space
  let e := Module.finBasis ℝ ℝ
  have h : LinearMap.id + V.comp U = (1 + ⟪n,y⟫) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    ext
    simp [V,U]
  change LinearMap.det (LinearMap.id + U.comp V) = _
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b e b,_root_.Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp e b e,← LinearMap.toMatrix_id e,← map_add,
    LinearMap.det_toMatrix,h,LinearMap.det_smul,LinearMap.det_id]
  simp

theorem updated_det (A : Matrix) (b n : Space) (a : A.IsInvertible) :
    (A + InnerProductSpace.rankOne ℝ b n).det = A.det * (1 + ⟪n,A.inverse b⟫) := by
  let D := ContinuousLinearMap.id ℝ Space + InnerProductSpace.rankOne ℝ (A.inverse b) n
  have h : A + InnerProductSpace.rankOne ℝ b n = A.comp D := by
    apply ContinuousLinearMap.ext
    intro v
    change A v + ⟪n,v⟫ • b = A (v + ⟪n,v⟫ • A.inverse b)
    rw [map_add,map_smul,a.self_apply_inverse]
  rw [h,← rank_one_det]
  exact LinearMap.det_comp A.toLinearMap D.toLinearMap

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
