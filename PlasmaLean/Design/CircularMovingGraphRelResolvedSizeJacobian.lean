/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeRays

/-! # The cone determinant in Cartesian coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Forms Contract
open Conduction.PlanarResponse.Opening.Meridian (cart cart_preserving)

namespace CrossingSize
variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {ρ : ℝ}

private theorem det_triple (A : Space →L[ℝ] Space) :
    A.det = ⟪cross (A (coordVec 0)) (A (coordVec 1)), A (coordVec 2)⟫ := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem scaled (a b : Space) (s : ℝ) :
    cross (s • a) (s • b) = s^2 • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

theorem differentiate (s : ContDiff ℝ 2 X) (U z : Space) :
    DifferentiableAt ℝ (cone U X) z ∧ ∀ v,
    fderiv ℝ (cone U X) z v =
      (z 2) • (fderiv ℝ X (z 0,z 1) (v 0,v 1)) + (v 2) • (X (z 0,z 1) - U) := by
  let p := fun i : Fin 3 => EuclideanSpace.proj i (𝕜:=ℝ)
  have a := (p 0).hasFDerivAt (x:=z) |>.prodMk (p 1).hasFDerivAt
  have d := ((s.differentiable (by norm_num)) (z 0,z 1)).hasFDerivAt.comp z a
  have g := (hasFDerivAt_const U z).add ((p 2).hasFDerivAt.smul
    (d.sub (hasFDerivAt_const U z)))
  change HasFDerivAt (cone U X) _ _ at g
  refine ⟨g.differentiableAt,fun v => ?_⟩
  rw [g.fderiv]
  simp [p,Function.comp_apply]

theorem cone_det (c : ContDiff ℝ 2 X) (U : Space) (q : Gross.Angle) (s : ℝ) :
    (fderiv ℝ (cone U X) (cart (q,s))).det =
      s^2 * ⟪Gross.normal X q, X q - U⟫ := by
  rw [det_triple]
  simp only [(differentiate c U (cart (q,s))).2]
  change ⟪cross (s • (fderiv ℝ X q ((coordVec 0) 0,(coordVec 0) 1)) +
      ((coordVec 0) 2) • (X q - U)) (s • (fderiv ℝ X q ((coordVec 1) 0,(coordVec 1) 1)) +
      ((coordVec 1) 2) • (X q - U)), s • (fderiv ℝ X q ((coordVec 2) 0,(coordVec 2) 1)) +
      ((coordVec 2) 2) • (X q - U)⟫ = _
  simp [coordVec,scaled,real_inner_smul_left,Gross.normal,
    show fderiv ℝ X q (0,0) = 0 from map_zero (fderiv ℝ X q)]

end CrossingSize

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
