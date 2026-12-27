/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereRotation

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
open Fields MeasureTheory Set Filter Topology Bath Bath.AngleTest Metric
open scoped RealInnerProductSpace ContDiff

variable {f : Space → ℝ} {d : Space → Space}

def spinTest (f : Space → ℝ) (d : Space → Space) (i : Fin 3) :=
  fun x => f x * ⟪d x,spin i x⟫

theorem spin_sum (θ : Ray) (cf : ContDiffAt ℝ 1 f (θ:Space)) (cd : ContDiffAt ℝ 1 d (θ:Space))
    (tan : ⟪d θ,(θ:Space)⟫ = 0) :
    ∑ i, fderiv ℝ (spinTest f d i) θ (spin i θ) =
      fderiv ℝ f θ (d θ) - f θ * kappa d θ := by
  have e (i : Fin 3) : fderiv ℝ (spinTest f d i) θ (spin i θ) =
      fderiv ℝ f θ (⟪d θ,spin i θ⟫ • spin i θ) +
      f θ * (⟪d θ,spin i (spin i θ)⟫ + ⟪fderiv ℝ d θ (spin i θ),spin i θ⟫) := by
    have a := cf.differentiableAt one_ne_zero
    have b := cd.differentiableAt one_ne_zero
    have j := (spin i).differentiableAt (x:=(θ:Space))
    change fderiv ℝ (f * fun x => ⟪d x,spin i x⟫) θ (spin i θ) = _
    rw [(a.hasFDerivAt.mul (b.inner ℝ j).hasFDerivAt).fderiv]
    simp [fderiv_inner_apply ℝ b j,add_comm]
  simp_rw [e]
  rw [Finset.sum_add_distrib,← map_sum,spin_frame,← Finset.mul_sum,Finset.sum_add_distrib,
    ← inner_sum,spin_total,real_inner_smul_right,tan]
  simp [kappa,sub_eq_add_neg]

theorem kappa_continuous (cd : ∀ θ : Ray, ContDiffAt ℝ 1 d (θ:Space)) :
    Continuous (kappa d) := by
  unfold kappa
  exact (continuous_finsetSum _ fun i _ =>
    let l := (spin i).continuous.comp continuous_subtypeVal
    ((ray_cont cd).2.clm_apply l).inner l).neg

theorem sphere_parts (cf : ∀ θ : Ray, ContDiffAt ℝ 1 f (θ:Space))
    (cd : ∀ θ : Ray, ContDiffAt ℝ 1 d (θ:Space))
    (tan : ∀ θ : Ray, ⟪d θ,(θ:Space)⟫ = 0) :
    (∫ θ : Ray, fderiv ℝ f θ (d θ) ∂sphereLaw) =
      ∫ θ : Ray, f θ * kappa d θ ∂sphereLaw := by
  have ct (i : Fin 3) (θ : Ray) : ContDiffAt ℝ 1 (spinTest f d i) (θ:Space) :=
    (cf θ).mul ((cd θ).inner ℝ (spin i).contDiff.contDiffAt)
  apply sub_eq_zero.mp
  rw [← integral_sub (ray_int ((ray_cont cf).2.clm_apply (ray_cont cd).1))
    (ray_int (g:=fun θ => f θ * kappa d θ) ((ray_cont cf).1.mul (kappa_continuous cd)))]
  simp_rw [← fun θ => spin_sum θ (cf θ) (cd θ) (tan θ)]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => rotation_zero (ct i) i
  exact fun i _ => ray_int ((ray_cont (ct i)).2.clm_apply ((spin i).continuous.comp continuous_subtypeVal))

end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup.Kirchhoff
