/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPressureSymbol

/-! # Frozen half-space pressure modes

The unit vector `n` points out of the half-space ⟪n,x⟫ ≤ 0. The phase includes
both real Fourier quadratures. Only nonzero tangential frequencies have
decaying harmonic extensions of this form with prescribed Neumann datum.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.HalfSpace
open Set Filter Topology Fields Vacuum Forms Real Fields.QSRank InnerProductSpace
open scoped RealInnerProductSpace Laplacian

def mode (n v : Space) (a θ : ℝ) (x : Space) :=
  a * exp (‖v‖ * ⟪n,x⟫) * sin (⟪v,x⟫ + θ)

private def companion (n v : Space) (a θ : ℝ) (x : Space) :=
  a * exp (‖v‖ * ⟪n,x⟫) * cos (⟪v,x⟫ + θ)

theorem mode_deriv (n v : Space) (a θ : ℝ) (x w : Space) :
    fderiv ℝ (mode n v a θ) x w =
      ‖v‖ * mode n v a θ x * ⟪n,w⟫ +
        a * exp (‖v‖ * ⟪n,x⟫) * cos (⟪v,x⟫ + θ) * ⟪v,w⟫ := by
  have dn := ((innerSL ℝ n).hasFDerivAt (x := x)).const_mul ‖v‖
  have dv := ((innerSL ℝ v).hasFDerivAt (x := x)).add_const θ
  have d := (dn.exp.const_mul a).mul dv.sin
  unfold mode
  erw [d.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

private theorem companion_deriv (n v : Space) (a θ : ℝ) (x w : Space) :
    fderiv ℝ (companion n v a θ) x w =
      ‖v‖ * companion n v a θ x * ⟪n,w⟫ - mode n v a θ x * ⟪v,w⟫ := by
  have dn := ((innerSL ℝ n).hasFDerivAt (x := x)).const_mul ‖v‖
  have dv := ((innerSL ℝ v).hasFDerivAt (x := x)).add_const θ
  have d := (dn.exp.const_mul a).mul dv.cos
  unfold companion mode
  erw [d.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

theorem harmonic {n v : Space} (unit : ‖n‖ = 1) (tan : ⟪v,n⟫ = 0) (a θ : ℝ) :
    HarmonicOnNhd (mode n v a θ) univ := by
  let f := mode n v a θ
  let g := companion n v a θ
  have c (w : Space) : ContDiff ℝ 2 (fun x => ⟪w,x⟫) := (innerSL ℝ w).contDiff
  have cf : ContDiff ℝ 2 f := by unfold f mode; fun_prop
  have cg : ContDiff ℝ 2 g := by unfold g companion; fun_prop
  let B := fun x => f x • (‖v‖ • n) + g x • v
  have db : Differentiable ℝ B := by
    exact ((cf.differentiable (by norm_num)).smul_const _).add
      ((cg.differentiable (by norm_num)).smul_const _)
  have div (x) : fieldDiv B x = 0 := by
    have df := cf.differentiable (by norm_num) x
    have dg := cg.differentiable (by norm_num) x
    have de (u : Space) : fieldDiv (fun _ => u) x = 0 := by simp [fieldDiv,divOp]
    have sum (A B : Space →L[ℝ] Space) : divOp (A+B) = divOp A + divOp B := by
      simp only [divOp,add_apply,PiLp.add_apply,Finset.sum_add_distrib]
    change fieldDiv ((fun y => f y • (‖v‖ • n)) + (fun y => g y • v)) x = 0
    rw [fieldDiv,fderiv_add (df.smul_const _) (dg.smul_const _),sum]
    erw [← fieldDiv,← fieldDiv,fieldDiv_smul df (differentiableAt_const _),
      fieldDiv_smul dg (differentiableAt_const _),de,de]
    unfold QSRank.along f g
    rw [mode_deriv,companion_deriv,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,unit,tan,real_inner_comm v n,tan,real_inner_self_eq_norm_sq]
    unfold companion
    ring
  let L : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
  have eq : fderiv ℝ f = L ∘ B := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (mode n v a θ) x w = ⟪B x,w⟫
    rw [mode_deriv]
    simp only [B,f,g,companion,inner_add_left,real_inner_smul_left]
    ring
  have lap (x) : Δ f x = 0 := by
    rw [laplacian_eq_sum_fderiv_fderiv,eq,
      fderiv_comp x L.differentiableAt (db x),L.fderiv]
    have h := div x
    unfold fieldDiv divOp at h
    change ∑ j, inner ℝ (fderiv ℝ B x (coordVec j)) (coordVec j) = 0
    simpa [coordVec,EuclideanSpace.inner_single_right] using h
  exact fun _ _ => ⟨cf.contDiffAt,Eventually.of_forall lap⟩


theorem ray_decay {n v : Space} (unit : ‖n‖ = 1) (tan : ⟪v,n⟫ = 0) (nv : v ≠ 0)
    (a θ : ℝ) {x : Space} (plane : ⟪n,x⟫ = 0) :
    Tendsto (fun t : ℝ => mode n v a θ (x-t • n)) atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (norm_pos_iff.mpr nv))
  simpa only [mode,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    unit,one_pow,mul_one,plane,tan,mul_zero,sub_zero,zero_sub,mul_neg,Function.comp_apply,
    id_eq,zero_mul] using (h.const_mul a).mul_const (sin (⟪v,x⟫ + θ))

theorem dirichlet_neumann {n v : Space} (unit : ‖n‖ = 1) (tan : ⟪v,n⟫ = 0)
    (a θ : ℝ) {x : Space} (plane : ⟪n,x⟫ = 0) :
    mode n v a θ x = a * sin (⟪v,x⟫ + θ) ∧
      fderiv ℝ (mode n v a θ) x n = ‖v‖ * mode n v a θ x := by
  constructor
  · simp [mode,plane]
  · rw [mode_deriv,real_inner_self_eq_norm_sq,unit,tan]
    ring

theorem neumann_dirichlet {n v : Space} (unit : ‖n‖ = 1) (tan : ⟪v,n⟫ = 0)
    (nv : v ≠ 0) (a θ : ℝ) {x : Space} (plane : ⟪n,x⟫ = 0) :
    fderiv ℝ (mode n v (a/‖v‖) θ) x n = a * sin (⟪v,x⟫ + θ) ∧
    mode n v (a/‖v‖) θ x = (a * sin (⟪v,x⟫ + θ)) / ‖v‖ := by
  obtain ⟨e,h⟩ := dirichlet_neumann unit tan (a/‖v‖) θ plane
  rw [h,e]
  have p := norm_pos_iff.mpr nv
  constructor <;> field_simp

/-- The harmonic correction for the datum `D_B cos(⟪v,x⟫+θ)` on the
half-space with outward normal `n`. -/
def correction (n v B : Space) (θ : ℝ) :=
  mode n v (-⟪v,B⟫ / ‖v‖) θ

theorem correction_neumann {n v : Space} (unit : ‖n‖ = 1) (tan : ⟪v,n⟫ = 0)
    (nv : v ≠ 0) (B : Space) (θ : ℝ) {x : Space} (plane : ⟪n,x⟫ = 0) :
    fderiv ℝ (correction n v B θ) x n =
      fderiv ℝ (fun y => cos (⟪v,y⟫ + θ)) x B := by
  have d := (((innerSL ℝ v).hasFDerivAt (x := x)).add_const θ).cos
  obtain ⟨e,h⟩ := dirichlet_neumann unit tan (-⟪v,B⟫ / ‖v‖) θ plane
  unfold correction
  erw [h,e,d.fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]
  have p := norm_pos_iff.mpr nv
  field_simp

theorem correction_response {n v B : Space} (tb : ⟪n,B⟫ = 0)
    (θ : ℝ) {x : Space} (plane : ⟪n,x⟫ = 0) :
    fderiv ℝ (correction n v B θ) x B =
      -(⟪v,B⟫^2 / ‖v‖) * cos (⟪v,x⟫ + θ) := by
  rw [correction,mode_deriv,tb,plane,mul_zero,mul_zero,exp_zero]
  ring


/-- Both normal conditions are stated using the interior outward normal `n`.
The exterior decays in the opposite direction to the interior. -/
theorem frozen_pair (i : CurvedFace) (q : CoilControl.AnglePoint) {v : Space}
    (tan : ⟪v,i.N q⟫ = 0) (nv : v ≠ 0) (θ : ℝ) :
    let n := -i.N q
    let A := i.X (i.toTestFace.map q)
    let B := i.Y (i.toTestFace.map q)
    let h := fun y => cos (⟪v,y⟫ + θ)
    ∃ a b : Space → ℝ, HarmonicOnNhd a univ ∧ HarmonicOnNhd b univ ∧
      ∀ x : Space, ⟪n,x⟫ = 0 →
        Tendsto (fun t : ℝ => a (x-t • n)) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ => b (x+t • n)) atTop (𝓝 0) ∧
        fderiv ℝ a x n = fderiv ℝ h x A ∧
        fderiv ℝ b x n = fderiv ℝ h x B ∧
        fderiv ℝ a x A - fderiv ℝ b x B = -(i.symbolNumerator q v / ‖v‖) * h x := by
  intro n A B h
  have unit : ‖n‖ = 1 := (norm_neg _).trans (i.unit q)
  have tv : ⟪v,n⟫ = 0 := by rw [show n = -i.N q from rfl,inner_neg_right,tan,neg_zero]
  have negunit : ‖-n‖ = 1 := (norm_neg _).trans unit
  have negtv : ⟪v,-n⟫ = 0 := by rw [inner_neg_right,tv,neg_zero]
  have ta : ⟪n,A⟫ = 0 := by
    change ⟪-i.N q,i.X (i.toTestFace.map q)⟫ = 0
    rw [inner_neg_left,real_inner_comm,← i.components.1 q,i.normal,neg_zero]
  have tb : ⟪-n,B⟫ = 0 := by
    change ⟪- -i.N q,i.Y (i.toTestFace.map q)⟫ = 0
    rw [neg_neg,real_inner_comm,← i.components.2 q,i.normal]
  refine ⟨correction n v A θ,-correction (-n) v B θ,harmonic unit tv _ _,
    (harmonic negunit negtv _ _).neg,?_⟩
  intro x hx
  have he : ⟪-n,x⟫ = 0 := by rw [inner_neg_left,hx,neg_zero]
  refine ⟨ray_decay unit tv nv _ _ hx,?_,correction_neumann unit tv nv A θ hx,?_,?_⟩
  · simpa only [correction,Pi.neg_apply,smul_neg,sub_neg_eq_add,neg_zero] using
      (ray_decay negunit negtv nv (-⟪v,B⟫ / ‖v‖) θ he).neg
  · rw [fderiv_neg,neg_apply,← map_neg]
    exact correction_neumann negunit negtv nv B θ he
  · rw [fderiv_neg,neg_apply,correction_response ta θ hx,correction_response tb θ he]
    unfold CurvedFace.symbolNumerator A B h
    ring

end PlasmaLean.Circular.Construction.Flow.Persist.HalfSpace
