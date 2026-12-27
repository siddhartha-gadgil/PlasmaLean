/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTailNormPowers

/-! # Spatial norm estimates for velocity moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
open Fields Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A F R : ℝ}

/-- The m-th power of the spatial L^(m/n) norm is at most B times A^n. -/
def Bound (μ : Measure X) (m n : ℕ) (B A : ℝ) (g : X → ℝ) : Prop :=
  Integrable (fun x => |g x|^((m:ℝ)/n)) μ ∧
  (∫ x, |g x|^((m:ℝ)/n) ∂μ)^n ≤ B*A^n

theorem bound {g E : X → ℝ} {B : ℝ} {m n : ℕ}
    (hn : n ≠ 0) (pb : 0 ≤ B) (ig : AEStronglyMeasurable g μ)
    (ie : Integrable E μ) (e : ∫ x, E x ∂μ ≤ A)
    (h : ∀ᵐ x ∂μ, 0 ≤ g x ∧ 0 ≤ E x ∧ g x ^ m ≤ B*E x ^ n) :
    Bound μ m n B A g := by
  let d := B^((n:ℝ)⁻¹)
  have pd : 0 ≤ d := by unfold d; positivity
  let u := fun x => |g x|^((m:ℝ)/n)
  have pu (x) : 0 ≤ u x := by unfold u; positivity
  have est : ∀ᵐ x ∂μ, u x ≤ d*E x := by
    filter_upwards [h] with x hx
    unfold u d
    rw [abs_of_nonneg hx.1,div_eq_mul_inv,Real.rpow_natCast_mul hx.1]
    apply (Real.rpow_le_rpow (pow_nonneg hx.1 m) hx.2.2
      (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
    rw [Real.mul_rpow pb (pow_nonneg hx.2.1 _),Real.pow_rpow_inv_natCast hx.2.1 hn]
  have iu : Integrable u μ := by
    apply (ie.const_mul d).mono' ((show Measurable (fun x : ℝ => |x|^((m:ℝ)/n)) by fun_prop).comp_aemeasurable ig.aemeasurable |>.aestronglyMeasurable)
    filter_upwards [est] with x hx
    change ‖u x‖ ≤ d * E x
    rwa [Real.norm_eq_abs,abs_of_nonneg (pu x)]
  have j := integral_mono_ae iu (ie.const_mul d) est
  rw [integral_const_mul] at j
  refine ⟨iu,?_⟩
  apply (pow_le_pow_left₀ (integral_nonneg pu) (j.trans (mul_le_mul_of_nonneg_left e pd)) n).trans
  rw [mul_pow]
  unfold d
  rw [Real.rpow_inv_natCast_pow pb hn]

/-- The spatial measure is arbitrary. Velocity is integrated against Lebesgue measure. -/
theorem spatial {f : X → Space → ℝ} (pf : 0 < F) (pr : 0 < R)
    (mf : Measurable (Function.uncurry f)) (a : ∀ᵐ x ∂μ, Slice F (f x))
    (ie : Integrable (fun x => energy (f x)) μ) (e : ∫ x, energy (f x) ∂μ ≤ A) :
    Bound μ 5 3 (C^5*F^2) A (fun x => mass (f x)) ∧
    Bound μ 5 4 (C^5*F) A (fun x => current (f x)) ∧
    Bound μ 6 5 ((C^5*F^2/R^14)^(((2:ℕ):ℝ)⁻¹)) A (fun x => outside R (f x)) := by
  have pc := C_pos
  have mc : Measurable (fun p : X × Space => ‖p.2‖*f p.1 p.2) :=
    measurable_snd.norm.mul mf
  refine ⟨bound (by norm_num) (by positivity) mf.aestronglyMeasurable.integral_prod_right' ie e ?_,
    bound (by norm_num) (by positivity) mc.aestronglyMeasurable.integral_prod_right' ie e ?_,
    bound (by norm_num) (by positivity)
      (mf.aestronglyMeasurable.integral_prod_right' (ν:=volume.restrict (closedBall (0:Space) R)ᶜ))
      ie e ?_⟩
  · exact a.mono fun _ s => ⟨s.nonneg.1,s.pos,(s.powers pf).1⟩
  · exact a.mono fun _ s => ⟨s.nonneg.2,s.pos,(s.powers pf).2⟩
  filter_upwards [a] with x s
  have t := (s.tail_mass pr).1
  refine ⟨t,s.pos,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (pow_nonneg s.pos _))
  rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) (by norm_num : (2:ℕ) ≠ 0),
    ← pow_mul,← pow_mul]
  exact s.tail_power pf pr

/-- Direct form for a bounded phase density with finite kinetic energy. -/
theorem phase [SFinite μ] {f : X → Space → ℝ} (pf : 0 < F) (pr : 0 < R)
    (mf : Measurable (Function.uncurry f))
    (a : ∀ᵐ p ∂μ.prod (volume : Measure Space), 0 ≤ f p.1 p.2 ∧ f p.1 p.2 ≤ F)
    (ie : Integrable (fun p : X × Space => ‖p.2‖^2*f p.1 p.2) (μ.prod volume))
    (e : (∫ p : X × Space, ‖p.2‖^2*f p.1 p.2 ∂μ.prod volume) ≤ A) :
    Bound μ 5 3 (C^5*F^2) A (fun x => mass (f x)) ∧
    Bound μ 5 4 (C^5*F) A (fun x => current (f x)) ∧
    Bound μ 6 5 ((C^5*F^2/R^14)^(((2:ℕ):ℝ)⁻¹)) A (fun x => outside R (f x)) := by
  apply spatial pf pr mf _ ie.integral_prod_left
  · rwa [integral_prod _ ie] at e
  filter_upwards [Measure.ae_ae_of_ae_prod a,ie.prod_right_ae] with x h i
  exact ⟨h,(mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,i⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
