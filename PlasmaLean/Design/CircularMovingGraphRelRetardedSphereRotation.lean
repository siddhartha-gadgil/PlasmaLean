/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereSpin

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
open Fields MeasureTheory Set Filter Topology Bath Bath.AngleTest Metric
open scoped RealInnerProductSpace ContDiff

variable {f : Space → ℝ}

theorem ray_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (c : ∀ θ : Ray, ContDiffAt ℝ 1 g (θ:Space)) :
    Continuous (fun θ : Ray => g θ) ∧ Continuous (fun θ : Ray => fderiv ℝ g θ) := by
  constructor
  · exact continuous_iff_continuousAt.mpr fun θ =>
      (c θ).continuousAt.comp continuous_subtypeVal.continuousAt
  exact continuous_iff_continuousAt.mpr fun θ =>
    ((c θ).continuousAt_fderiv one_ne_zero).comp continuous_subtypeVal.continuousAt

theorem ray_int {g : Ray → ℝ} (c : Continuous g) : Integrable g sphereLaw :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rotation_zero (cf : ∀ θ : Ray, ContDiffAt ℝ 1 f (θ:Space)) (i : Fin 3) :
    (∫ θ : Ray, fderiv ℝ f θ (spin i θ) ∂sphereLaw) = 0 := by
  let R := fun t => (turnLinear t (i,true)).toLinearIsometryEquiv rfl
  let U := fun (t : ℝ) (θ : Ray) => f (AngleTest.orbit i θ t)
  let V := fun (t : ℝ) (θ : Ray) => fderiv ℝ f (AngleTest.orbit i θ t)
    (deriv (AngleTest.orbit i θ) t)
  have eq (t : ℝ) : (∫ θ, U t θ ∂sphereLaw) = ∫ θ : Ray, f θ ∂sphereLaw :=
    (preserves_solidAngle (R t)).integral_comp (onDirections (R t)).measurableEmbedding
      (fun θ => f θ)
  have cu (t) : Continuous (U t) := (ray_cont cf).1.comp (onDirections (R t)).continuous
  have m : Continuous (fun z : ℝ × Ray => ((z.2:Space),z.1)) :=
    (continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst
  have cv : Continuous (Function.uncurry V) := by
    have a : Continuous (fun z : ℝ × Ray => onDirections (R z.1) z.2) :=
      ((orbit_smooth i).continuous.comp m).subtype_mk _
    exact ((ray_cont cf).2.comp a).clm_apply
      ((joint_deriv (n:=0) ((orbit_smooth i).of_le (by simp))).continuous.comp m)
  have d (θ : Ray) (t : ℝ) : HasDerivAt (fun s => U s θ) (V t θ) t := by
    have k : ContDiff ℝ ∞ (AngleTest.orbit i θ) :=
      (orbit_smooth i).comp (contDiff_const.prodMk contDiff_id)
    exact ((cf (onDirections (R t) θ)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((k.differentiable (by simp) t).hasDerivAt)
  obtain ⟨C,b⟩ := ((isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_univ (X:=Ray))).exists_bound_of_continuousOn cv.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=U) (F':=V)
    (μ:=sphereLaw) (bound:=fun _ => C)
    (Icc_mem_nhds (neg_lt_zero.mpr one_pos) one_pos)
    (Eventually.of_forall fun t => (cu t).aestronglyMeasurable) (ray_int (cu 0))
    (cv.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun θ t ht => b (t,θ) ⟨ht,mem_univ _⟩)
    (integrable_const _) (ae_of_all _ fun θ t _ => d θ t)).2
  simp_rw [eq] at h
  apply Eq.trans _ (h.unique (hasDerivAt_const _ _))
  apply integral_congr_ae
  filter_upwards with θ
  simp only [V,spin_zero,(spin_deriv i θ).deriv]

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
