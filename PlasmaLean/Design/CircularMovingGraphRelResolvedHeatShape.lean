/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.MeasureTheory.Function.AreaFormula.Basic
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeTori

/-! # Area control by a lifted graph -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Forms Contract
namespace CrossingSize
namespace Shape

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := WithLp 2 (Space × Plane)

def graph (r : ℝ) (f : Plane → Space) (x : Plane) : Ambient :=
  WithLp.toLp 2 (f x,r • x)

def tangent (r : ℝ) (A : Plane →L[ℝ] Space) : Plane →L[ℝ] Ambient :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Plane).symm.toContinuousLinearMap.comp
    (A.prod (r • ContinuousLinearMap.id ℝ Plane))

theorem deriv {f : Plane → Space} {x : Plane} (p : DifferentiableAt ℝ f x) (r : ℝ) :
    HasFDerivAt (graph r f) (tangent r (fderiv ℝ f x)) x :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Space Plane).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (p.hasFDerivAt.prodMk ((r • ContinuousLinearMap.id ℝ Plane).hasFDerivAt))

theorem graph_injective {r : ℝ} (p : 0 < r) (f : Plane → Space) :
    Function.Injective (graph r f) := by
  intro x y h
  exact smul_right_injective Plane p.ne' (congrArg WithLp.snd h)

theorem tangent_injective {r : ℝ} (p : 0 < r) (A : Plane →L[ℝ] Space) :
    Function.Injective (tangent r A) :=
  graph_injective p A

def factor (r : ℝ) (A : Plane →L[ℝ] Space) : ℝ := (tangent r A).toLinearMap.normDet

theorem factor_nonneg (r : ℝ) (A : Plane →L[ℝ] Space) : 0 ≤ factor r A :=
  LinearMap.normDet_nonneg _

def columns (r : ℝ) (A : Plane →L[ℝ] Space) (j : Fin 2) : Ambient :=
  tangent r A ((EuclideanSpace.basisFun (Fin 2) ℝ) j)

theorem square (r : ℝ) (A : Plane →L[ℝ] Space) :
    factor r A ^ 2 =
      ⟪columns r A 0, columns r A 0⟫ * ⟪columns r A 1, columns r A 1⟫ -
        ⟪columns r A 0, columns r A 1⟫ ^ 2 := by
  have h := (tangent r A).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.gram_apply] at h
  change factor r A ^ 2 = _ at h
  rw [sq (inner ℝ _ _)]
  rw [h]
  refine congrArg (⟪columns r A 0, columns r A 0⟫ * ⟪columns r A 1, columns r A 1⟫ - ·) ?_
  exact congrArg (⟪columns r A 0, columns r A 1⟫ * ·) (real_inner_comm (columns r A 0) (columns r A 1))

theorem continuous_factor : Continuous (fun q : ℝ × (Plane →L[ℝ] Space) => factor q.1 q.2) := by
  have k (j : Fin 2) : Continuous (fun q : ℝ × (Plane →L[ℝ] Space) => columns q.1 q.2 j) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ Space Plane).symm.continuous.comp
      ((continuous_snd.clm_apply (continuous_const (y:=b j))).prodMk
      (continuous_fst.smul (continuous_const (y:=b j))))
  have p : Continuous (fun q : ℝ × (Plane →L[ℝ] Space) => factor q.1 q.2 ^ 2) := by
    simp only [square]
    exact (((k 0).inner (k 0)).mul ((k 1).inner (k 1))).sub (((k 0).inner (k 1)).pow 2)
  simpa only [Real.sqrt_sq (factor_nonneg _ _)] using p.sqrt

end Shape
end CrossingSize

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
