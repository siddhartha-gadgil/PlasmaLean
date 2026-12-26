/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallNormal

/-! # Differentiating the moving tangency constraint -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology



open Fields
open scoped RealInnerProductSpace

private theorem tangent_triple_zero (D : Plane →L[ℝ] Space) (v : Plane) :
    ⟪D v,cross (D (1,0)) (D (0,1))⟫ = 0 := by
  have e : D v = v.1 • D (1,0) + v.2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    simp
  rw [e]
  simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

variable {K : ℝ → Plane → Space} {H : Plane → Space} {q : Plane}

/-- Pointwise differentiated tangency. The tangent coordinates of the field
need not themselves vary differentiably with the parameter. -/
theorem tangent_derivative {b : ℝ → Space} {V : Space}
    (db : HasDerivAt b V 0)
    (d₁ : HasDerivAt (fun t => fderiv ℝ (K t) q (1,0)) (fderiv ℝ H q (1,0)) 0)
    (d₂ : HasDerivAt (fun t => fderiv ℝ (K t) q (0,1)) (fderiv ℝ H q (0,1)) 0)
    (tan : ∀ᶠ t in 𝓝 (0:ℝ), ∃ v, fderiv ℝ (K t) q v = b t) :
    ⟪V,cross (fderiv ℝ (K 0) q (1,0)) (fderiv ℝ (K 0) q (0,1))⟫ +
    ⟪b 0,cross (fderiv ℝ H q (1,0)) (fderiv ℝ (K 0) q (0,1))⟫ +
    ⟪b 0,cross (fderiv ℝ (K 0) q (1,0)) (fderiv ℝ H q (0,1))⟫ = 0 := by
  have d := db.inner ℝ ((crossBilinear.hasFDerivAt.comp_hasDerivAt 0 d₁).clm_apply d₂)
  have z : (fun t => ⟪b t,crossBilinear (fderiv ℝ (K t) q (1,0))
      (fderiv ℝ (K t) q (0,1))⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by
    filter_upwards [tan] with t ht
    obtain ⟨v,hv⟩ := ht
    rw [← hv]
    exact tangent_triple_zero _ _
  have e := d.deriv.symm.trans (z.deriv_eq.trans (hasDerivAt_const (0:ℝ) (0:ℝ)).deriv)
  simp only [Function.comp_apply,inner_add_right,crossBilinear_apply] at e
  rw [add_comm,← add_assoc] at e
  exact e

/-- For an affine motion the derivative of each chart column is the
corresponding column of the displacement derivative. -/
theorem affine_chart_derivative
    (aff : ∀ t p, K t p = K 0 p + t • H p)
    (dk : DifferentiableAt ℝ (K 0) q) (dh : DifferentiableAt ℝ H q) (v : Plane) :
    HasDerivAt (fun t => fderiv ℝ (K t) q v) (fderiv ℝ H q v) 0 := by
  have eq (t : ℝ) : fderiv ℝ (K t) q v =
      fderiv ℝ (K 0) q v + t • fderiv ℝ H q v := by
    rw [show K t = K 0 + t • H from funext (aff t),
      fderiv_add dk (dh.const_smul t),fderiv_const_smul dh,add_apply,smul_apply]
  rw [funext eq]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (fderiv ℝ H q v)).const_add
    (fderiv ℝ (K 0) q v))

end PlasmaLean.Circular.Construction.Flow.Persist
