/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellCosineMagnetic
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObstructionLocal

/-! # A square-integrable, solenoidal static Maxwell field is zero -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate
open Kirchhoff Metric

namespace Obstruction

open scoped RealInnerProductSpace ContDiff

theorem sinc_limit (ξ : Space) (p : ξ ≠ 0) :
    Tendsto (fun t : ℝ => (sine ξ t:ℂ)/(t:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ => (1 / freq ξ) / t) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
  rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos pt,sine,abs_div,abs_of_pos (nonzero p)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.abs_sin_le_one _) (nonzero p).le) pt.le

theorem average_zero (U V : State) :
    Tendsto (fun t : ℝ =>
      (∫ ξ, (sine ξ t:ℂ) * inner ℂ (fourier U ξ) (fourier V ξ)) / (t:ℂ))
      atTop (𝓝 0) := by
  let f := fun ξ => inner ℂ (fourier U ξ) (fourier V ξ)
  have i : Integrable f volume := L2.integrable_inner _ _
  simp_rw [← integral_div]
  suffices Tendsto (fun t : ℝ => ∫ ξ, (sine ξ t:ℂ)*f ξ/(t:ℂ))
      atTop (𝓝 (∫ _ : Space, (0:ℂ))) by simpa only [integral_zero] using this
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ i.norm ?_
  · filter_upwards with t
    have m : Measurable (fun ξ => (sine ξ t:ℂ)) := by unfold sine freq; fun_prop
    simp_rw [div_eq_mul_inv]
    exact (m.aestronglyMeasurable.mul i.aestronglyMeasurable).mul aestronglyMeasurable_const
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
    filter_upwards [nonzero_ae] with ξ h
    rw [norm_div,norm_mul,Complex.norm_real t,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr p.ne'),mul_comm]
    exact mul_le_mul_of_nonneg_left (sine_bound t h) (norm_nonneg _)
  filter_upwards [nonzero_ae] with ξ h
  simpa only [div_mul_eq_mul_div,zero_mul] using (sinc_limit ξ h).mul_const (f ξ)

variable {U V : State}

theorem static_pair (d : Graph U 0)
    (e : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (m : reverse U = -U)
    {A : Space → Space} (v : ∀ᵐ x, V x = magnetic (A x))
    (c : ContDiff ℝ ∞ A) (k : HasCompactSupport A) :
    inner ℂ U V = 0 := by
  let F (t : ℝ) := ∫ ξ, (sine ξ t:ℂ) * inner ℂ (fourier U ξ) (fourier V ξ)
  have j (t : ℝ) : HasDerivAt F (inner ℂ U V) t := by
    have h := cosine_pairing U V t
    simp_rw [pairing_sphere,← magnetic_pair e m v c k,stationary d] at h
    exact h
  have a : ∀ᶠ t : ℝ in atTop, F t / (t:ℂ) = inner ℂ U V := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=F) (fun s _ => j s) (intervalIntegrable_const (μ:=volume) (a:=0) (b:=t))
    rw [intervalIntegral.integral_const,sub_zero,show F 0 = 0 by simp [F,sine],
      sub_zero,Complex.real_smul] at z
    rw [← z,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]
  exact tendsto_nhds_unique tendsto_const_nhds ((average_zero U V).congr' a)


theorem static_magnetic {B : Space → Space} (d : Graph U 0)
    (e : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) → divergence U φ ψ = 0)
    (b : ∀ᵐ x, U x = magnetic (B x)) :
    ∀ᵐ x, B x = 0 := by
  have m : reverse U = -U := by
    apply Lp.ext
    filter_upwards [reverse_ae U,Lp.coeFn_neg U,b] with x r i j
    rw [r,i,Pi.neg_apply,j]
    ext l
    fin_cases l <;> simp [parity,magnetic]
  have f (a : Space) : ∀ᵐ x, inner ℂ (magnetic a) (U x) = 0 := by
    have i : LocallyIntegrable (fun x => inner ℂ (magnetic a) (U x)) volume := by
      have c := ((Lp.memLp U).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2))
      have j := (c.mono c.aestronglyMeasurable.norm
        (ae_of_all _ fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)).continuous_mul
        (continuous_const (y:=‖magnetic a‖))
      exact j.mono ((innerSL ℂ (magnetic a)).continuous.comp_aestronglyMeasurable c.aestronglyMeasurable)
        (ae_of_all _ fun _ => (norm_inner_le_norm _ _).trans (le_abs_self _))
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero i
    intro g cg kg
    let A := fun x => g x • a
    have ca : ContDiff ℝ ∞ A := cg.smul contDiff_const
    have ka : HasCompactSupport A := kg.smul_right
    have lp : MemLp (magnetic ∘ A) 2 volume :=
      (magnetic.continuous.comp ca.continuous).memLp_of_hasCompactSupport
        (ka.comp_left (map_zero magnetic))
    have z : inner ℂ (lp.toLp _) U = 0 :=
      inner_eq_zero_symm.mp (static_pair d e m lp.coeFn_toLp ca ka)
    rw [L2.inner_def] at z
    refine Eq.trans (integral_congr_ae ?_) z
    filter_upwards [lp.coeFn_toLp] with x hx
    rw [hx,Function.comp_apply,show A x = g x • a from rfl,map_smul,
      ← Complex.coe_smul (g x) (magnetic a),inner_smul_left]
    simp [Complex.real_smul]
  have h := ae_all_iff.mpr (fun i : Fin 3 => f (EuclideanSpace.single i 1))
  filter_upwards [h,b] with x a hx
  ext i
  specialize a i
  rw [hx,pair_mag] at a
  simpa using a

end Obstruction
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
