/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBudgetDerivative

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

variable {t : ℝ}

theorem l1_curve_deriv {f : ℝ → Total} {v : Total} {F : ℝ → Phase → ℝ}
    (eq : ∀ s, f s =ᵐ[ν] F s) (me : ∀ s, Measurable (F s))
    (d : ∀ᵐ z ∂ν, HasDerivAt (fun s => F s z) (v z) t)
    {b : Phase → ℝ} (i : Integrable b ν)
    (bd : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ z ∂ν, ‖_root_.slope (fun r => F r z) t s‖ ≤ b z) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  let G := fun s z => ‖_root_.slope (fun r => F r z) t s - v z‖
  have h : Tendsto (fun s => ∫ z, G s z ∂ν) (𝓝[≠] t) (𝓝 (∫ _z, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun s => ?_)
      ?_ (i.add (L1.integrable_coeFn v).norm) ?_
    · simp only [G,slope_def_module]
      exact (((((me s).sub (me t)).aestronglyMeasurable.const_smul ((s-t)⁻¹)).sub
        (Lp.aestronglyMeasurable v)).norm)
    · filter_upwards [bd] with s hs
      filter_upwards [hs] with z hz
      exact (norm_norm _).le.trans ((norm_sub_le _ _).trans (add_le_add hz le_rfl))
    filter_upwards [d] with z dz
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivAt_iff_tendsto_slope.mp dz)
  rw [integral_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (_root_.slope f t s) v,
    Lp.coeFn_smul ((s-t)⁻¹) (f s - f t),Lp.coeFn_sub (f s) (f t),eq s,eq t] with z a l j x y
  rw [a]
  simp only [Pi.sub_apply,G,slope_def_module,l,Pi.smul_apply,j,x,y]

structure Entropy where
  val : ℝ → ℝ
  grad : ℝ → ℝ
  zero : val 0 = 0
  C : ℝ≥0
  lip : LipschitzWith C val
  deriv : ∀ x, HasDerivAt val (grad x) x
  cont : Continuous grad
  bound : ∀ x, ‖grad x‖ ≤ C
  tangent : ∀ x y, grad x * (y-x) ≤ val y - val x

namespace Entropy
variable (b : Entropy)

def lift : Total → Total := b.lip.compLp b.zero

theorem lift_ae (f : Total) : b.lift f =ᵐ[ν] (fun z => b.val (f z)) :=
  b.lip.coeFn_compLp b.zero f

theorem term_int (f v : Total) : Integrable (fun z => b.grad (f z) * v z) ν :=
  (L1.integrable_coeFn v).bdd_mul (b.cont.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f)) (ae_of_all _ fun _ => b.bound _)

def term (f v : Total) := (b.term_int f v).toL1 _

theorem term_ae (f v : Total) : b.term f v =ᵐ[ν] (fun z => b.grad (f z) * v z) :=
  (b.term_int f v).coeFn_toL1

theorem line (f v : Total) (t : ℝ) :
    HasDerivAt (fun s => b.lift (f + (s-t) • v)) (b.term f v) t := by
  let F := fun (s : ℝ) z => b.val (f z + (s-t)*v z)
  refine l1_curve_deriv (F:=F) (fun s => ?_) (fun s => ?_) ?_
    ((L1.integrable_coeFn v).norm.const_mul (b.C:ℝ)) ?_
  · filter_upwards [b.lift_ae (f + (s-t) • v),Lp.coeFn_add f ((s-t) • v),Lp.coeFn_smul (s-t) v]
      with z e a l
    simp only [F,e,a,l,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · exact b.lip.continuous.measurable.comp ((Lp.stronglyMeasurable f).measurable.add
      (measurable_const.mul (Lp.stronglyMeasurable v).measurable))
  · filter_upwards [b.term_ae f v] with z e
    have g := ((((hasDerivAt_id' t).sub_const t).mul_const (v z)).const_add (f z))
    rw [e]
    simpa only [F,Function.comp_def,sub_self,zero_mul,add_zero,one_mul] using (b.deriv _).comp t g
  filter_upwards [self_mem_nhdsWithin] with s hs
  have st : s-t ≠ 0 := sub_ne_zero.mpr hs
  filter_upwards with z
  simp only [F,slope_def_module,sub_self,zero_mul,add_zero,norm_smul]
  refine (mul_le_mul_of_nonneg_left (b.lip.norm_sub_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [add_sub_cancel_left,norm_mul,norm_inv]
  have ns := norm_ne_zero_iff.mpr st
  field_simp
end Entropy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
