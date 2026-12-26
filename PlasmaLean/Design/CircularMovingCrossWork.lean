/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCrossLift

/-! # Surface work as the sum of three fluxes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Fields Forms Vacuum MeasureTheory Construction.Flow Construction.Flow.Persist
open scoped RealInnerProductSpace

private theorem cross_coordinates (n B Y : Space) (unit : ‖n‖ = 1) (tan : ⟪B,n⟫ = 0) :
    ∑ k : Fin 3, cross n B k * ⟪cross Y (coordVec k),n⟫ = ⟪Y,B⟫ := by
  have e : ∑ k : Fin 3, cross n B k * ⟪cross Y (coordVec k),n⟫ =
      ⟪n,n⟫ * ⟪Y,B⟫ - ⟪B,n⟫ * ⟪Y,n⟫ := by
    rw [PiLp.inner_apply n n]
    simp [coordVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  rw [e,tan,real_inner_self_eq_norm_sq,unit]
  ring

/-- The positive sign comes from taking the cross product in the order
Y followed by the lifted normal cross field. -/
theorem cross_work (i : CurvedFace) {B Y : Space → Space} {h : AnglePoint → ℝ}
    {Z : Fin 3 → Space → ℝ} (cb : Continuous (B ∘ i.toTestFace.map)) (cy : Continuous Y)
    (ch : Continuous h) (tan : ∀ q, ⟪B (i.toTestFace.map q),i.N q⟫ = 0)
    (tr : ∀ k q, Z k (i.toTestFace.map q) = h q * cross (i.N q) (B (i.toTestFace.map q)) k) :
    shapeWork i B h Y =
      ∑ k : Fin 3, ∫ q, flux i (fun y => Z k y • cross (Y y) (coordVec k)) q ∂cellMeasure := by
  have ca : Continuous i.area := jac_cont i.toClockFace
  have cn := i.normal_analytic.continuous
  have cv : Continuous (Y ∘ i.toTestFace.map) := cy.comp i.ak.continuous
  have ci (k : Fin 3) :
      Integrable (flux i (fun y => Z k y • cross (Y y) (coordVec k))) cellMeasure := by
    apply cell_integrable
    unfold flux
    simp_rw [tr]
    have c := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((crossBilinear.continuous.comp cn).clm_apply cb)
    exact ca.mul (((ch.mul c).smul ((crossBilinear.continuous.comp cv).clm_apply
      (show Continuous (fun _ : AnglePoint => coordVec k) from continuous_const))).inner cn)
  unfold shapeWork
  erw [cell_eq ((ca.mul ch).mul (cv.inner cb)),← integral_finsetSum _ (fun k _ => ci k)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.mul_apply,Function.comp_apply,flux,tr,real_inner_smul_left]
  rw [← cross_coordinates (i.N q) _ _ (i.unit q) (tan q),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A zero trace removes the entire flux through the other boundary. -/
theorem cross_flux_zero (j : CurvedFace) (Y : Space → Space) {Z : Fin 3 → Space → ℝ}
    (van : ∀ k q, Z k (j.toTestFace.map q) = 0) (k : Fin 3) :
    (∫ q, flux j (fun y => Z k y • cross (Y y) (coordVec k)) q ∂cellMeasure) = 0 := by
  simp [flux,van]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
