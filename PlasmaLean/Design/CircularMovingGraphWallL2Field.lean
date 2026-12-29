/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2CurvatureOpen

/-! # Magnetic pressure derivatives from tangential C¹ traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B : Map3} {δ ε l m : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

/-- Only differentiability at the face is used in the ambient volume.
The C¹ hypothesis concerns the two-dimensional trace. -/
structure FaceField (K : Map3) (X : Space → Space) : Prop where
  smooth : ContDiff ℝ 1 (X ∘ K)
  tangent : ∀ q, ∃ v, fderiv ℝ K q v = X (K q)
  deriv : ∀ q, DifferentiableAt ℝ X (K q)
  curl : ∀ q, fieldCurl X (K q) = 0

variable {K N : Map3}

private theorem symmetric (L : Space →L[ℝ] Space) (h : curlOp L = 0) (u v : Space) :
    ⟪L u, v⟫ = ⟪L v, u⟫ := by
  rw [curlOp_eq_zero_iff] at h
  have key (w : Space) :
      L w = w 0 • L (coordVec 0) + w 1 • L (coordVec 1) + w 2 • L (coordVec 2) := by
    conv_lhs => rw [show w = w 0 • coordVec 0 + w 1 • coordVec 1 + w 2 • coordVec 2 by
      ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul]
  rw [key u, key v]
  simp only [inner_add_left, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  rw [h 1 0, h 2 0, h 2 1]
  ring

private theorem magnetic_derivative {X : Space → Space} {x : Space}
    (c : DifferentiableAt ℝ X x) (n : Space) :
    HasDerivAt (fun t : ℝ => ‖X (x+t • n)‖^2/2)
      ⟪fderiv ℝ X x n,X x⟫ 0 := by
  have path : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const n).const_add x
  have d : DifferentiableAt ℝ X (x + (0:ℝ) • n) := by simpa
  simpa [real_inner_comm] using ((d.hasFDerivAt.comp_hasDerivAt 0 path).norm_sq.div_const 2)

theorem FaceField.pressure_continuous (h : FaceField K X)
    (ck : ContDiff ℝ 2 K) (imm : ∀ q, Function.Injective (fderiv ℝ K q))
    (cn : Continuous N) : Continuous (fun q => ⟪fderiv ℝ X (K q) (N q),X (K q)⟫) := by
  let c := fun (F : Label) (z : Plane) => ⟪surfaceGrad K F z,X (K z)⟫
  have sm {F : Label} (hf : ContDiff ℝ 2 F) : ContDiff ℝ 1 (c F) :=
    (surfaceGrad_order 1 ck hf imm).inner ℝ h.smooth
  let U (q : Plane) := (c Prod.fst q,c Prod.snd q)
  have u : Continuous U := (sm contDiff_fst).continuous.prodMk (sm contDiff_snd).continuous
  have e : (fun q => ⟪fderiv ℝ X (K q) (N q),X (K q)⟫) =
      fun q => ⟪fderiv ℝ (X ∘ K) q (U q),N q⟫ := by
    funext q
    obtain ⟨v,hv⟩ := h.tangent q
    have id (F : Label) : c F q = fderiv ℝ F q v := by
      unfold c
      rw [← hv]
      exact (surfaceGrad_spec (imm q)).2 v
    have ev : U q = v := by
      unfold U
      rw [id,id,hasFDerivAt_fst.fderiv,hasFDerivAt_snd.fderiv]
      rfl
    rw [fderiv_comp q (h.deriv q) (ck.differentiable (by norm_num) q),
      ContinuousLinearMap.comp_apply,ev,hv,symmetric _ (h.curl q)]
  rw [e]
  exact ((h.smooth.continuous_fderiv one_ne_zero).clm_apply u).inner cn

theorem jump_eq (x : FaceField K X) (y : FaceField K Y) (N : Map3) (q : Plane) :
    normalJump K N X Y q = faceJac K q *
      (⟪fderiv ℝ X (K q) (N q),X (K q)⟫ - ⟪fderiv ℝ Y (K q) (N q),Y (K q)⟫) := by
  have d : DifferentiableAt ℝ (pressureDifference X Y) (K q) :=
    by
      have e := (((x.deriv q).norm_sq ℝ).mul_const (2:ℝ)⁻¹).sub
        (((y.deriv q).norm_sq ℝ).mul_const (2:ℝ)⁻¹)
      change DifferentiableAt ℝ (fun w => ‖X w‖^2/2 - ‖Y w‖^2/2) (K q)
      simp only [div_eq_mul_inv]
      exact e
  have path : HasDerivAt (fun t : ℝ => K q + t • N q) (N q) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (N q)).const_add (K q)
  have a : DifferentiableAt ℝ (pressureDifference X Y) (K q + (0:ℝ) • N q) := by simpa
  have b := a.hasFDerivAt.comp_hasDerivAt 0 path
  rw [zero_smul,add_zero] at b
  unfold normalJump
  exact congrArg (faceJac K q * ·)
    (b.unique ((magnetic_derivative (x.deriv q) _).sub (magnetic_derivative (y.deriv q) _)))

theorem jump_continuous (x : FaceField K X) (y : FaceField K Y)
    (ck : ContDiff ℝ 2 K) (imm : ∀ q, Function.Injective (fderiv ℝ K q))
    (cn : Continuous N) : Continuous (normalJump K N X Y) := by
  rw [funext (jump_eq x y N)]
  exact (areaJet_continuous.comp (ck.continuous_fderiv (by norm_num))).mul
    ((x.pressure_continuous ck imm cn).sub (y.pressure_continuous ck imm cn))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
