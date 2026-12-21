/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPolarDet

/-! # Oriented area and the determinant of a locally conjugate map -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Filter Topology

theorem InvariantGraph.area_det (L : Plane →L[ℝ] Plane) (a b : Plane) :
    area (L a) (L b) = L.det * area a b := by
  have e (x : Plane) : L x = x.1 • L (1,0) + x.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [plane_det_formula,e a,e b]
  simp [area]
  ring

theorem det_pullback {C T P : Plane → Plane} {x : Plane} (eq : P ∘ C =ᶠ[𝓝 x] C ∘ T)
    (dp : DifferentiableAt ℝ P (C x)) (dc : DifferentiableAt ℝ C x)
    (dt : DifferentiableAt ℝ T x) (dy : DifferentiableAt ℝ C (T x)) :
    (fderiv ℝ P (C x)).det * (fderiv ℝ C x).det =
      (fderiv ℝ C (T x)).det * (fderiv ℝ T x).det := by
  have mul (L M : Plane →L[ℝ] Plane) : (L.comp M).det = L.det * M.det :=
    LinearMap.det_comp L.toLinearMap M.toLinearMap
  rw [← mul,← mul,← fderiv_comp x dp dc,← fderiv_comp x dy dt,eq.fderiv_eq]

end PlasmaLean.Circular.Construction.Flow
