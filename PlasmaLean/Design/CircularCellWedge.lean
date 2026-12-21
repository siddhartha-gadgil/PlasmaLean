/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCellIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Vanishing integral of the exterior product of two lifted differentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


private def prodDiff (F G : ℝ × ℝ → ℝ) (v q : ℝ × ℝ) : ℝ :=
  G q * fderiv ℝ F q v + F q * fderiv ℝ G q v

variable {F G H : ℝ × ℝ → ℝ} {C : NNReal}

private theorem prodDiff_int (lip : LipschitzWith C F) (cg : ContDiff ℝ 1 G) (v : ℝ × ℝ) :
    Integrable (prodDiff F G v) angleCell := by
  have c : Continuous (fun q => fderiv ℝ G q v) :=
    (cg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine Integrable.add ?_ (continuous_cell (lip.continuous.mul c))
  apply Integrable.mono' (continuous_cell (cg.continuous.norm.mul
    (continuous_const (y := (C : ℝ) * ‖v‖))))
    (cg.continuous.measurable.mul (measurable_fderiv_apply_const ℝ F v)).aestronglyMeasurable
  refine Eventually.of_forall fun q => ?_
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ F q).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _))) (norm_nonneg _)

private theorem prodDiff_slice (lip : LipschitzWith C F) (cg : ContDiff ℝ 1 G)
    {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (cp : ContDiff ℝ 1 p)
    (dp : ∀ u, HasDerivAt p v u) (df : ∀ᵐ u, DifferentiableAt ℝ F (p u)) :
    (∫ u in Ioc (-π) π, prodDiff F G v (p u)) =
      F (p π)*G (p π) - F (p (-π))*G (p (-π)) := by
  have cf : AbsolutelyContinuousOnInterval (F ∘ p) (-π) π :=
    lip.comp_absolutelyContinuousOnInterval cp.contDiffOn.absolutelyContinuousOnInterval
  have c : AbsolutelyContinuousOnInterval (G ∘ p) (-π) π :=
    (cg.comp cp).contDiffOn.absolutelyContinuousOnInterval
  rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) (cf.integral_deriv_mul_eq_sub c)
  filter_upwards [df] with u hu
  intro _
  rw [(hu.hasFDerivAt.comp_hasDerivAt u (dp u)).deriv,
    (((cg.differentiable one_ne_zero) (p u)).hasFDerivAt.comp_hasDerivAt u (dp u)).deriv]
  simp only [prodDiff,Function.comp_apply,mul_comm]

private theorem mixed (ch : ContDiff ℝ 2 H) (q v w : ℝ × ℝ) :
    fderiv ℝ (fun p => fderiv ℝ H p v) q w = fderiv ℝ (fun p => fderiv ℝ H p w) q v := by
  have dh : ContDiff ℝ 1 (fderiv ℝ H) := ch.fderiv_right (by norm_num)
  have d := dh.differentiable one_ne_zero q
  rw [fderiv_clm_apply d (differentiableAt_const v),fderiv_clm_apply d (differentiableAt_const w)]
  simpa using (ch.contDiffAt (x := q)).isSymmSndFDerivAt (by simp) w v

theorem cell_wedge {m l : ℝ} (lip : LipschitzWith C F)
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (ft : ∀ x t, F (x,t+2*π) = F (x,t)+m)
    (ch : ContDiff ℝ 2 H) (hx : ∀ x t, H (x+2*π,t) = H (x,t))
    (ht : ∀ x t, H (x,t+2*π) = H (x,t)+l) :
    (∫ q, (fderiv ℝ H q (0,1)*fderiv ℝ F q (1,0) -
      fderiv ℝ H q (1,0)*fderiv ℝ F q (0,1)) ∂angleCell) = 0 := by
  let G := fun v q : ℝ × ℝ => fderiv ℝ H q v
  have cg (v) : ContDiff ℝ 1 (G v) :=
    (ch.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have df : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, DifferentiableAt ℝ F q :=
    lip.ae_differentiableAt
  have ds : ∀ᵐ q : ℝ × ℝ ∂volume.prod volume, DifferentiableAt ℝ F q.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae df
  have shift (a : ℝ × ℝ) (b : ℝ) (h : ∀ q, H (q+a) = H q+b) (q v : ℝ × ℝ) :
      G v (q+a) = G v q := by
    unfold G
    rw [← fderiv_comp_add_right,funext h,fderiv_add_const]
  have e : -π + 2*π = π := by ring
  have ip : (∫ q, prodDiff F (G (0,1)) (1,0) q ∂angleCell) = 0 := by
    unfold angleCell
    rw [integral_prod_symm _ (prodDiff_int lip (cg (0,1)) (1,0))]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero ..)
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod ds)] with t dt
    have gx : G (0,1) (π,t) = G (0,1) (-π,t) := by
      simpa [e] using shift (2*π,0) 0 (by rintro ⟨x,u⟩; simp [hx]) (-π,t) (0,1)
    have f : F (π,t) = F (-π,t) := by simpa only [e] using fx (-π) t
    exact (prodDiff_slice lip (cg (0,1)) (p := fun x => (x,t)) (v := (1,0)) (by fun_prop)
      (fun x => (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)) dt).trans (by rw [gx,f,sub_self])
  have zero : (∫ x in Ioc (-π) π, G (1,0) (x,-π)) = 0 := by
    have c : Continuous (fun x => G (1,0) (x,-π)) := (cg _).continuous.comp (by fun_prop)
    rw [← intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
    have d (x : ℝ) : HasDerivAt (fun u => H (u,-π)) (G (1,0) (x,-π)) x :=
      ((ch.differentiable (by norm_num) (x,-π)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (-π))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => H (u,-π))
      (fun x _ => d x) (c.intervalIntegrable ..),sub_eq_zero]
    simpa only [e] using hx (-π) (-π)
  have it : (∫ q, prodDiff F (G (1,0)) (0,1) q ∂angleCell) = 0 := by
    unfold angleCell
    rw [integral_prod _ (prodDiff_int lip (cg (1,0)) (0,1))]
    refine Eq.trans (integral_congr_ae (g := fun x => m*G (1,0) (x,-π)) ?_)
      (by rw [integral_const_mul,zero,mul_zero])
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod df)] with x dx
    have gt : G (1,0) (x,π) = G (1,0) (x,-π) := by
      simpa [e] using shift (0,2*π) l (by rintro ⟨u,t⟩; simp [ht]) (x,-π) (1,0)
    have f : F (x,π) = F (x,-π)+m := by simpa only [e] using ft x (-π)
    exact (prodDiff_slice lip (cg (1,0)) (p := fun t => (x,t)) (v := (0,1)) (by fun_prop)
      (fun t => (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)) dx).trans (by rw [gt,f]; ring)
  have eq (q : ℝ × ℝ) :
      fderiv ℝ H q (0,1)*fderiv ℝ F q (1,0) - fderiv ℝ H q (1,0)*fderiv ℝ F q (0,1) =
      prodDiff F (G (0,1)) (1,0) q - prodDiff F (G (1,0)) (0,1) q := by
    unfold prodDiff G
    rw [mixed ch q (0,1) (1,0),add_sub_add_right_eq_sub]
  simp_rw [eq]
  rw [integral_sub (prodDiff_int lip (cg (0,1)) (1,0)) (prodDiff_int lip (cg (1,0)) (0,1)),
    ip,it,sub_self]

end PlasmaLean.Circular.Construction.Flow
