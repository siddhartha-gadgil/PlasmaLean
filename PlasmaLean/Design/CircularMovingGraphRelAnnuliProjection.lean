/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliWave

/-! # A coordinate projection of the tangent plane -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry


private theorem choose_minor (u v : Space)
    (h : 0 < ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2) :
    ∃ i j : Fin 3, Real.sqrt (⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2) ≤
      3 * |u i * v j - v i * u j| := by
  let d := Real.sqrt (⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2)
  have e : d^2 = (u 1*v 2-v 1*u 2)^2 + (u 2*v 0-v 2*u 0)^2 + (u 0*v 1-v 0*u 1)^2 := by
    rw [show d^2 = _ from Real.sq_sqrt h.le]
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    simp
    ring
  by_contra! r
  have a (i j : Fin 3) : 9*(u i*v j-v i*u j)^2 < d^2 := by
    have t := pow_lt_pow_left₀ (r i j) (by positivity) (show (2:ℕ) ≠ 0 by decide)
    rw [mul_pow,sq_abs] at t
    rw [show (3:ℝ)^2 = 9 by norm_num] at t
    exact t
  linarith only [e,a 1 2,a 2 0,a 0 1,sq_nonneg d]

/-- Precondition the source by a minor of the derivative. This controls
the Jacobian and the inverse speed by absolute constants simultaneously. -/
theorem adapted {F : Plane → Space} {q : Plane}
    (inj : Function.Injective (fderiv ℝ F q)) :
    ∃ P : Plane ≃L[ℝ] Plane, 0 < |P.toContinuousLinearMap.det| ∧
      faceJac F q ≤ 3 * |P.toContinuousLinearMap.det| ∧
      ∀ w, ‖P w‖ ≤ ‖fderiv ℝ F q w‖ := by
  let A := fderiv ℝ F q
  obtain ⟨i,j,h⟩ := choose_minor _ _ (surface_gram_pos inj)
  let B := ((EuclideanSpace.proj i).comp A).prod ((EuclideanSpace.proj j).comp A)
  have b : faceJac F q ≤ 3 * |B.det| := by
    rw [plane_det_formula]
    exact h
  have d : 0 < |B.det| := by
    have p : 0 < faceJac F q := Real.sqrt_pos.mpr (surface_gram_pos inj)
    linarith
  let P := (LinearMap.equivOfDetNeZero B.toLinearMap (abs_pos.mp d)).toContinuousLinearEquiv
  refine ⟨P,d,b,fun w => ?_⟩
  change ‖B w‖ ≤ ‖A w‖
  rw [Prod.norm_def]
  exact max_le (PiLp.norm_apply_le (A w) i) (PiLp.norm_apply_le (A w) j)


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
