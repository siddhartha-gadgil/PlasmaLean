/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereParts

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
open Fields MeasureTheory Set Filter Topology Bath Bath.AngleTest Metric
open scoped RealInnerProductSpace ContDiff

theorem sphere_shifted_parts {d : Space → Space} (k : Space → ℝ) (ck : ContDiff ℝ 1 k)
    (cd : ∀ θ : Ray, ContDiffAt ℝ 1 d (θ:Space))
    (tan : ∀ θ : Ray, ⟪d θ,(θ:Space)⟫ = 0) (y : Space) (r : ℝ) :
    (∫ θ : Ray, r * fderiv ℝ k (y-r • (θ:Space)) (d θ) ∂sphereLaw) =
      -∫ θ : Ray, k (y-r • (θ:Space)) * kappa d θ ∂sphereLaw := by
  let A := fun x : Space => y-r • x
  have c : ContDiff ℝ 1 A := by unfold A; fun_prop
  change _ = -∫ θ : Ray, (k ∘ A) θ * kappa d θ ∂sphereLaw
  rw [← sphere_parts (f:=k ∘ A) (fun _ => (ck.comp c).contDiffAt) cd tan,← integral_neg]
  apply integral_congr_ae
  filter_upwards with θ
  have a : HasFDerivAt A (-(r • ContinuousLinearMap.id ℝ Space)) (θ:Space) :=
    ((hasFDerivAt_id (𝕜:=ℝ) (θ:Space)).const_smul r).const_sub y
  rw [((ck.differentiable one_ne_zero (A θ)).hasFDerivAt.comp (θ:Space) a).fderiv]
  simp [A]

theorem kappa_joint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : X → Space → Space}
    (cd : ∀ x : X, ∀ θ : Ray, ContDiffAt ℝ 1 (Function.uncurry d) (x,(θ:Space))) :
    Continuous (fun p : X × Ray => kappa (d p.1) p.2) := by
  let j := fun p : X × Ray => (p.1,(p.2:Space))
  have cj : Continuous j := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have e (x : X) (θ : Ray) : fderiv ℝ (d x) θ =
      (fderiv ℝ (Function.uncurry d) (x,(θ:Space))).comp (ContinuousLinearMap.inr ℝ X Space) :=
    (((cd x θ).differentiableAt one_ne_zero).hasFDerivAt.comp (θ:Space)
      ((hasFDerivAt_const x (θ:Space) (𝕜:=ℝ)).prodMk (hasFDerivAt_id _))).fderiv
  have cf : Continuous (fun p : X × Ray => fderiv ℝ (Function.uncurry d) (j p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      ((cd p.1 p.2).continuousAt_fderiv one_ne_zero).comp (f:=j) (cj.continuousAt (x:=p))
  unfold kappa
  simp_rw [e]
  exact (continuous_finsetSum _ fun i _ =>
    let l := (spin i).continuous.comp (continuous_subtypeVal.comp continuous_snd)
    ((cf.clm_comp continuous_const).clm_apply l).inner l).neg

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
