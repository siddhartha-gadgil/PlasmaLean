/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallMaterialMotion

/-! # Eulerian derivatives of the pushed field and relative mass -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace

namespace WallPath

variable {Φ : ℝ → Space ≃ₜ Space} {Z B : Space → Space} {x : Space}

/-- Relative mass density in the current coordinates for a positive Jacobian. -/
def materialMass (φ : Space ≃ₜ Space) (x : Space) :=
  (fderiv ℝ φ (φ.symm x)).det⁻¹

/-- The initial Jacobian acts as the identity. -/
theorem material_jac_initial (e : Φ 0 = Homeomorph.refl _) (x : Space) :
    fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ Space := by
  rw [e]
  exact fderiv_id (𝕜 := ℝ)

/-- The initial determinant is one. -/
theorem material_det_initial (e : Φ 0 = Homeomorph.refl _) (x : Space) :
    (fderiv ℝ (Φ 0) x).det = 1 := by
  rw [material_jac_initial e]
  exact LinearMap.det_id

/-- The relative mass is one at the identity. -/
theorem materialMass_initial (e : Φ 0 = Homeomorph.refl _) :
    materialMass (Φ 0) = fun _ => 1 := by
  funext x
  rw [materialMass, material_det_initial e, inv_one]

/-- The pushed field equals the original field at the initial time. -/
theorem material_field_initial (e : Φ 0 = Homeomorph.refl _) (B : Space → Space) :
    pushField (Φ 0) B = B := by
  funext x
  rw [pushField, material_det_initial e, material_jac_initial e, e]
  simp

/-- Both Eulerian paths are jointly continuously differentiable near
the initial slice wherever the background is C¹. -/
theorem material_joint (e : Φ 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2)) (cb : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (fun p : ℝ × Space => pushField (Φ p.1) B p.2) (0, x) ∧
    ContDiffAt ℝ 1 (fun p : ℝ × Space => materialMass (Φ p.1) p.2) (0, x) := by
  let Y := fun p : ℝ × Space => (Φ p.1).symm p.2
  let A := fun p : ℝ × Space => fderiv ℝ (Φ p.1) (Y p)
  have cy : ContDiffAt ℝ 1 Y (0, x) := (material_inverse e c x).of_le (by norm_num)
  have ca : ContDiffAt ℝ 1 A (0, x) := by
    have j : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Space => ⇑(Φ p.1))) :=
      c.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact j.contDiffAt.fderiv cy (by norm_num)
  have det := material_det.contDiffAt.comp (0, x) ca
  have nz : (A (0, x)).det ≠ 0 := (material_det_initial e _).trans_ne one_ne_zero
  have cb' : ContDiffAt ℝ 1 B (Y (0, x)) := by simpa [Y, e] using cb
  exact ⟨((det.abs nz).inv (abs_ne_zero.mpr nz)).smul
    (ca.clm_apply (cb'.comp _ cy)), det.inv nz⟩

/-- The Eulerian derivative subtracts advection from the derivative
sampled along the material point. -/
private theorem subtract_advection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Space → E} {u : E} {z : Space} (e : Φ 0 = Homeomorph.refl _)
    (d : HasDerivAt (fun s => Φ s x) z 0)
    (df : ContDiffAt ℝ 1 (Function.uncurry F) (0, x))
    (a : HasDerivAt (fun s => F s (Φ s x)) u 0) :
    HasDerivAt (fun s => F s x) (u - fderiv ℝ (F 0) x z) 0 := by
  let J := fderiv ℝ (Function.uncurry F) (0, x)
  have j : HasFDerivAt (Function.uncurry F) J (0, x) :=
    (df.differentiableAt one_ne_zero).hasFDerivAt
  have b : HasDerivAt (fun s => F s (Φ s x)) (J (1, z)) 0 :=
    j.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' _).prodMk d) (by simp [e])
  have k : fderiv ℝ (F 0) x = J.comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    (j.comp x (hasFDerivAt_prodMk_right (0 : ℝ) x)).fderiv
  rw [a.unique b, k, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_sub,
    show ((1, z) - (0, z) : ℝ × Space) = (1, 0) by simp]
  exact j.comp_hasDerivAt (f := fun t => (t, x)) 0
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))

/-- Taking a time derivative at a fixed spatial point gives the frozen curl
and minus the divergence. These formulas require no global inverse path law. -/
theorem material_rates_at (e : Φ 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 (fun p : ℝ × Space => Φ p.1 p.2)) (cb : ContDiffAt ℝ 1 B x)
    (div : fieldDiv B x = 0) (dz : DifferentiableAt ℝ Z x)
    (d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => Φ s y) (Z y) 0) :
    HasDerivAt (fun s => pushField (Φ s) B x) (frozen Z B x) 0 ∧
    HasDerivAt (fun s => materialMass (Φ s) x) (-fieldDiv Z x) 0 := by
  obtain ⟨cg, cm⟩ := material_joint e c cb
  have a := material_det_rate e c d
  have i : HasDerivAt (fun s => (fderiv ℝ (Φ s) x).det⁻¹) (-fieldDiv Z x) 0 := by
    simpa only [material_det_initial e, one_pow, div_one] using!
      a.inv ((material_det_initial e x).trans_ne one_ne_zero)
  have m : HasDerivAt (fun s => materialMass (Φ s) (Φ s x)) (-fieldDiv Z x) 0 := by
    simpa only [materialMass, Homeomorph.symm_apply_apply] using i
  have b : HasDerivAt (fun s => fderiv ℝ (Φ s) x (B x)) (fderiv ℝ Z x (B x)) 0 := by
    simpa using (material_jac_rate c d).clm_apply (hasDerivAt_const 0 (B x))
  have g : HasDerivAt (fun s => pushField (Φ s) B (Φ s x)) (transport Z B x) 0 := by
    have y := i.smul b
    rw [material_det_initial e, material_jac_initial e, inv_one, one_smul,
      ContinuousLinearMap.id_apply, neg_smul, ← sub_eq_add_neg] at y
    refine y.congr_of_eventuallyEq ?_
    have z : 0 < (fderiv ℝ (Φ 0) x).det := by rw [material_det_initial e]; exact one_pos
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds z)] with s hs
    rw [pushField, Homeomorph.symm_apply_apply, abs_of_pos hs]
    rfl
  have g' := subtract_advection (F := fun s => pushField (Φ s) B) e d.self_of_nhds cg g
  have m' := subtract_advection (F := fun s => materialMass (Φ s)) e d.self_of_nhds cm m
  rw [material_field_initial e, transport_eq dz (cb.differentiableAt one_ne_zero) div,
    add_sub_cancel_right] at g'
  rw [materialMass_initial e, fderiv_const_apply, zero_apply, sub_zero] at m'
  exact ⟨g', m'⟩

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
