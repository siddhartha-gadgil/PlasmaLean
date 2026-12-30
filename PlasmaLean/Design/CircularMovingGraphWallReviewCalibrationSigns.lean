/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationDistance

/-! # Correct orientation of normal rays after the equilibrium deformation -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

/-- A corrected plasma solid and the oriented reference that labels it. -/
structure Solid (Ψ : Space ≃ₜ Space) (i : CurvedFace) (P : Set Space) : Prop where
  reg : RegularMove Ψ
  op : IsOpen P
  image : Ψ '' core i.R i.z = P
  oriented : i.Outward (core i.R i.z)

theorem Solid.cl (a : Solid Ψ i P) : closure P = P ∪ range (movedPoint Ψ i) := by
  rw [← a.image,← Ψ.image_closure,i.closure_core_eq a.oriented,image_union,← range_comp]
  rfl

theorem Solid.not_mem (a : Solid Ψ i P) (q : Plane) : movedPoint Ψ i q ∉ P := by
  obtain ⟨d,pd,part⟩ := a.oriented
  intro h
  have c : Continuous (fun r : ℝ => Ψ (i.tube (r,q))) :=
    Ψ.continuous.comp ((i.tube_analytic i.normal_analytic).continuous.comp
      (continuous_id.prodMk continuous_const))
  have z := c.continuousAt (x := 0)
  have e : ∀ᶠ r : ℝ in 𝓝[>] 0, Ψ (i.tube (r,q)) ∈ P :=
    (z.eventually (a.op.mem_nhds (by simpa [CurvedFace.tube,CurvedFace.ray,movedPoint] using h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,t,u⟩ := (e.and (Ioo_mem_nhdsGT pd)).exists
  rw [← a.image,Ψ.injective.mem_set_image] at t
  exact (part r u q).2 (subset_closure t)

theorem incoming_derivative (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (q : Plane) :
    HasDerivAt (fun r : ℝ => distOut b (Ψ (i.tube (r,q))))
      ‖conormal Ψ i q‖⁻¹ 0 := by
  have d : HasDerivAt (fun r : ℝ => i.tube (r,q)) (-i.N q) 0 := by
    have z := ((hasDerivAt_id' (0:ℝ)).smul_const (-i.N q)).const_add (i.map q)
    rw [one_smul] at z
    exact z
  have m := ((h.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 d)
  have e := (coordinate _ (strip_mem b q)).differentiableAt (by norm_num)
  have k : (Ψ ∘ fun r : ℝ => i.tube (r,q)) 0 = movedPoint Ψ i q := by
    simp [CurvedFace.tube,CurvedFace.ray,movedPoint]
  have j := (k.symm ▸ e : DifferentiableAt ℝ (distOut b) ((Ψ ∘ fun r : ℝ => i.tube (r,q)) 0))
    |>.hasFDerivAt.comp_hasDerivAt 0 m
  rw [k,dist_deriv b h,show i.tube (0,q) = i.map q by simp [CurvedFace.tube,CurvedFace.ray],
    map_neg,outward,inner_neg_left,inner_neg_right,neg_neg,movedNormal,real_inner_smul_right,
    show ⟪fderiv ℝ Ψ (i.map q) (i.N q),conormal Ψ i q⟫ = 1 by
      rw [conormal,ContinuousLinearMap.adjoint_inner_right,(h.invert _).inverse_apply_self,
        real_inner_self_eq_norm_sq,i.unit,one_pow],mul_one] at j
  exact j

theorem sign_near (h : RegularMove Ψ) (b : Audit.Custom.Normal Ψ i) (q : Plane) :
    ∀ᶠ r : ℝ in 𝓝[≠] 0, Ψ (i.tube (r,q)) ∈ strip b ∧
      0 < r⁻¹ * distOut b (Ψ (i.tube (r,q))) := by
  have t := hasDerivAt_iff_tendsto_slope_zero.mp (incoming_derivative h b q)
  have c : Continuous (fun r : ℝ => Ψ (i.tube (r,q))) :=
    Ψ.continuous.comp ((i.tube_analytic i.normal_analytic).continuous.comp
      (continuous_id.prodMk continuous_const))
  have z := (c.continuousAt (x := 0)).eventually ((strip_open b).mem_nhds
    (by simpa [CurvedFace.tube,CurvedFace.ray,movedPoint] using strip_mem b q))
  have p := t.eventually (lt_mem_nhds (inv_pos.mpr (norm_pos_iff.mpr (h.conormal_ne i q))))
  apply (z.filter_mono nhdsWithin_le_nhds).and
  have k : Ψ (i.tube (0,q)) = movedPoint Ψ i q := by simp [CurvedFace.tube,CurvedFace.ray,movedPoint]
  simpa only [zero_add,k,dist_zero,sub_zero,smul_eq_mul] using p

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
