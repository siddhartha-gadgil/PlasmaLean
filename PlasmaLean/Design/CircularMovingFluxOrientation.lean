/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitEstimate

/-! # The orientation sign and first-order transverse flux coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Filter Topology


open Fields CoilControl.SmoothBoundary
open scoped RealInnerProductSpace

variable (i : CurvedFace)

/-- One orientation sign works on the entire angular plane. -/
theorem flux_orientation :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
      (fderiv ℝ i.toTestFace.map q (0,1)) = (σ * i.area q) • i.N q := by
  obtain ⟨c,nc,ori⟩ := normal_orientation i
  let D := fderiv ℝ i.toTestFace.map
  have a (q) : i.area q = ‖cross (D q (1,0)) (D q (0,1))‖ := by
    change Real.sqrt (⟪D q (1,0),D q (1,0)⟫ * ⟪D q (0,1),D q (0,1)⟫ -
      ⟪D q (1,0),D q (0,1)⟫^2) = _
    have gram (u v : Space) :
        ⟪cross u v,cross u v⟫ = ⟪u,u⟫ * ⟪v,v⟫ - ⟪u,v⟫^2 := by
      simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three,EuclideanSpace.real_norm_sq_eq]
      ring
    rw [← gram,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have e (q) : cross (D q (1,0)) (D q (0,1)) = (c⁻¹ * i.area q) • i.N q := by
    rw [mul_smul,ori,inv_smul_smul₀ nc]
  refine ⟨c⁻¹,?_,e⟩
  have p : 0 < i.area 0 := jac_positive i.toClockFace _
  have h := a 0
  rw [e,norm_smul,i.unit,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos p] at h
  exact mul_right_cancel₀ p.ne' (h.symm.trans (one_mul _).symm)

private theorem components_aux (u v H : Space) (a b : ℝ) :
    (⟪a • u + b • v,cross H v⟫,⟪a • u + b • v,cross u H⟫) =
    (-⟪H,cross u v⟫) • (a,b) := by
  ext <;> simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

/-- Tangential components of the variation cancel from both flux coordinates. -/
theorem flux_components {σ : ℝ}
    (ori : ∀ q, cross (fderiv ℝ i.toTestFace.map q (1,0))
      (fderiv ℝ i.toTestFace.map q (0,1)) = (σ * i.area q) • i.N q)
    {B : Space → Space} {A : Plane → Plane} {H : Plane → Space} {h : Plane → ℝ}
    (frame : ∀ q, fderiv ℝ i.toTestFace.map q (A q) = B (i.toTestFace.map q))
    (tr : ∀ q, ⟪H q,i.N q⟫ = h q) (q : Plane) :
    (⟪B (i.toTestFace.map q),cross (H q) (fderiv ℝ i.toTestFace.map q (0,1))⟫,
      ⟪B (i.toTestFace.map q),cross (fderiv ℝ i.toTestFace.map q (1,0)) (H q)⟫) =
      (-σ) • ((i.area q * h q) • A q) := by
  have eq : B (i.toTestFace.map q) =
      (A q).1 • fderiv ℝ i.toTestFace.map q (1,0) +
      (A q).2 • fderiv ℝ i.toTestFace.map q (0,1) := by
    rw [← frame,← map_smul,← map_smul,← map_add]
    simp
  rw [eq,components_aux,ori,real_inner_smul_right,tr,smul_smul,neg_mul,mul_assoc]

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
