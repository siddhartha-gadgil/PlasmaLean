/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingComplexLoads

/-! # Smooth periodic area and curvature jump for curved faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open CoilControl CoilControl.SmoothBoundary
open scoped ComplexConjugate

namespace CurvedFace

variable (i : CurvedFace)

/-- The area factor descends to the angular torus. -/
theorem area_periodic : Periodic i.area := by
  constructor
  · intro x y
    simpa [area] using jac_per (K := i.toTestFace.map) i.emb.periodicTorus.torusMap_add_θ (x,y)
  · intro x y
    simpa [area] using jac_per (K := i.toTestFace.map) i.emb.periodicTorus.torusMap_add_φ (x,y)

/-- Immersion ensures that division by the area preserves smoothness. -/
theorem inv_area_smooth {n : WithTop ℕ∞} : ContDiff ℝ n (i.area)⁻¹ :=
  i.area_smooth.inv (fun q => (jac_positive i.toClockFace q).ne')

/-- The reciprocal surface weight is periodic in both angles. -/
theorem inv_area_periodic : Periodic (i.area)⁻¹ := by
  constructor <;> intro x y <;>
    simp [i.area_periodic.first,i.area_periodic.second]

/-- Smoothness of the curvature jump follows from the analytic embedding,
the tangent frame and the analytic unit normal. -/
theorem jump_smooth {n : WithTop ℕ∞} : ContDiff ℝ n i.jump := by
  have cu : ContDiff ℝ n i.U := i.frame.choose_spec.choose_spec.1.contDiff
  have cv : ContDiff ℝ n i.V := i.frame.choose_spec.choose_spec.2.1.contDiff
  have cn : ContDiff ℝ n i.N := i.normal_analytic.contDiff
  have ck : ContDiff ℝ n (fderiv ℝ (fderiv ℝ i.toTestFace.map)) := i.ak.fderiv.fderiv.contDiff
  exact (((ck.clm_apply cu).clm_apply cu).inner ℝ cn).sub
    (((ck.clm_apply cv).clm_apply cv).inner ℝ cn)

/-- The jump respects every period of the embedded torus. -/
theorem jump_period {d : Plane} (per : ∀ q, i.toTestFace.map (q+d) = i.toTestFace.map q)
    (q : Plane) : i.jump (q+d) = i.jump q := by
  have dk (t) : fderiv ℝ i.toTestFace.map (t+d) = fderiv ℝ i.toTestFace.map t := by
    rw [← fderiv_comp_add_right,funext per]
  have ddk : fderiv ℝ (fderiv ℝ i.toTestFace.map) (q+d) =
      fderiv ℝ (fderiv ℝ i.toTestFace.map) q := by
    rw [← fderiv_comp_add_right,funext dk]
  have u : i.U (q+d) = i.U q := by
    apply (show Function.Injective (fderiv ℝ i.toTestFace.map (q+d)) from i.emb.immersion _)
    rw [i.components.1,per,dk,i.components.1]
  have v : i.V (q+d) = i.V q := by
    apply (show Function.Injective (fderiv ℝ i.toTestFace.map (q+d)) from i.emb.immersion _)
    rw [i.components.2,per,dk,i.components.2]
  unfold jump bend
  rw [ddk,u,v,i.per d per q]

/-- Both standard angular translations preserve the curvature jump. -/
theorem jump_periodic : Periodic i.jump := by
  constructor
  · intro x y
    simpa using i.jump_period i.emb.periodicTorus.torusMap_add_θ (x,y)
  · intro x y
    simpa using i.jump_period i.emb.periodicTorus.torusMap_add_φ (x,y)

end CurvedFace
end PlasmaLean.Circular.Construction.Flow.Persist
