/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PlasmaLean.Design.CircularMovingOrbitDescent
public import PlasmaLean.Design.CircularMovingSmoothLiftTranslation
public import PlasmaLean.Design.CircularMovingShiftMetric

/-! # Dyadic Jacobian estimates from ambient displacement energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Filter Topology MeasureTheory Real Metric
open CoilControl CoilControl.Newton Frequency
open scoped ContDiff fwdDiff

/-- An operator-valued L² norm needs no inner product on the target. -/
theorem lp_two_mass {E : Type*} [NormedAddCommGroup E] {μ : Measure Space}
    (f : Lp E 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [Lp.norm_def,toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable f)]
  norm_num [← one_div,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

namespace AmbientShift

variable (P : AmbientShift) {U : Space → Space} (cu : ContDiff ℝ 1 U)
  (ku : HasCompactSupport U)

/-- Spatial Jacobian of the transported displacement, as a curve in L². -/
def orbitJac (cu : ContDiff ℝ 1 U) (ku : HasCompactSupport U) (t : ℝ) :
    Lp (Space →L[ℝ] Space) 2 (volume : Measure Space) :=
  (((cu.comp ((P.regular t).of_le (by simp))).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
    ((ku.comp_homeomorph (P.homeomorph t)).fderiv ℝ)).toLp _

include cu ku

private theorem orbitJac_diff (n j : ℕ) (t : ℝ) :
    (fun x => (Δ_[dyStep j] ^[n] (P.orbitJac cu ku) t) x) =ᵐ[volume]
      fderiv ℝ (shiftedMotion P U n j ∘ P.move t) := by
  have e (m) (z : ℝ) : shiftedMotion P U m j ∘ P.move z =
      fun x => Δ_[dyStep j] ^[m] (fun r => U (P.move r x)) z := by
    funext x
    simp only [Function.comp_apply,shiftedMotion,← P.add]
    rw [fwdDiff_iter_comp_add (f := fun t => U (P.move t x)),zero_add]
  rw [e]
  induction n generalizing t with
  | zero => exact MemLp.coeFn_toLp (((cu.comp ((P.regular t).of_le (by simp))).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      ((ku.comp_homeomorph (P.homeomorph t)).fderiv ℝ))
  | succ n ih =>
    have c (z : ℝ) : Differentiable ℝ (fun x => Δ_[dyStep j] ^[n]
        (fun r => U (P.move r x)) z) := by
      rw [← e]
      exact ((shiftedMotion_smooth P cu _ _).differentiable one_ne_zero).comp
        ((P.regular z).differentiable (by simp))
    simp only [Function.iterate_succ_apply',fwdDiff]
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [ih (t+dyStep j),ih t] with x hx hy
    rw [Pi.sub_apply,hx,hy,← fderiv_sub (c _ x) (c _ x)]
    rfl

omit cu in
private theorem shifted_compact (n j : ℕ) : HasCompactSupport (shiftedMotion P U n j) := by
  suffices ∀ z, HasCompactSupport (fun x => Δ_[dyStep j] ^[n] (fun r => U (P.move r x)) z)
    from this 0
  induction n with
  | zero => exact fun z => ku.comp_homeomorph (P.homeomorph z)
  | succ n ih =>
      intro z
      simp only [Function.iterate_succ_apply',fwdDiff]
      exact (ih (z+dyStep j)).sub (ih z)

/-- Each dyadic increment is represented by the derivative of the transported increment. -/
theorem orbitJac_mass (n j : ℕ) (t : ℝ) :
    ‖Δ_[dyStep j] ^[n] (P.orbitJac cu ku) t‖^2 =
      ∫ x, ‖fderiv ℝ (shiftedMotion P U n j ∘ P.move t) x‖^2 := by
  rw [lp_two_mass]
  apply integral_congr_ae
  filter_upwards [P.orbitJac_diff cu ku n j t] with x hx
  rw [hx]

theorem orbitJac_square {n : ℕ} (energy :
    Summable (fun j : ℕ => ((2:ℝ)^j)^(2*n+1) * motionEnergy (shiftedMotion P U (n+1) j))) :
    SquareSteps n (fun j => Δ_[dyStep j] ^[n+1] (P.orbitJac cu ku) 0) := by
  apply energy.of_nonneg_of_le (fun j => by positivity)
  intro j
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [P.orbitJac_mass cu ku, show P.move 0 = id from funext P.zero, Function.comp_id]
  have c := shiftedMotion_smooth P cu (n+1) j
  have k := P.shifted_compact ku (n+1) j
  have a := ((c.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
    (μ := volume) (p := 2) (k.fderiv ℝ))
  have b := (c.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
    k)
  have a' := (memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a
  have b' := (memLp_two_iff_integrable_sq_norm b.aestronglyMeasurable).mp b
  exact integral_mono a' (a'.add b') (fun x => le_add_of_nonneg_right (sq_nonneg _))

omit cu ku in
private theorem cdet : Continuous (fun A : Space →L[ℝ] Space => A.det) := by
  have e (A : Space →L[ℝ] Space) : A.det =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis A.toLinearMap).det :=
    (LinearMap.det_toMatrix _ _).symm
  have c (i j : Fin 3) : Continuous
      (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single j 1) i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      (continuous_id.clm_apply continuous_const)
  simp_rw [e,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]
  fun_prop

omit cu ku in
private theorem jac_bound (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, ∀ x : Space,
    ‖P.jac t x‖^2 ≤ C * |(P.jac t x).det| := by
  obtain ⟨L,k,h⟩ := P.compact
  let r (p : ℝ × Space) := ‖P.jac p.1 p.2‖^2 / |(P.jac p.1 p.2).det|
  have cr : Continuous r := by
    have c : Continuous (fun p : ℝ × Space => P.jac p.1 p.2) := P.jac_smooth.continuous
    exact (c.norm.pow 2).div ((cdet.comp c).abs) (fun p => abs_ne_zero.mpr (P.det_ne_zero _ _))
  obtain ⟨C,hC⟩ := ((isCompact_Icc : IsCompact (Icc 0 b)).prod k).exists_bound_of_continuousOn
    cr.continuousOn
  refine ⟨max C 1,by positivity,fun t ht x => ?_⟩
  by_cases hx : x ∈ L
  · apply (div_le_iff₀ (abs_pos.mpr (P.det_ne_zero t x))).mp
    exact (le_abs_self (r (t,x))).trans ((hC (t,x) ⟨ht,hx⟩).trans (le_max_left _ _))
  · have e : P.move t =ᶠ[𝓝 x] id := by
      filter_upwards [k.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact h t y hy
    have di : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
    simp [jac,e.fderiv_eq,di]

omit cu ku in
private theorem jac_integral {Z : Space → Space} (cz : ContDiff ℝ 1 Z)
    (kz : HasCompactSupport Z) (t C : ℝ)
    (h : ∀ x, ‖P.jac t x‖^2 ≤ C * |(P.jac t x).det|) :
    (∫ x, ‖fderiv ℝ (Z ∘ P.move t) x‖^2) ≤ C * ∫ x, ‖fderiv ℝ Z x‖^2 := by
  have d (x) (_ : x ∈ (univ : Set Space)) : HasFDerivWithinAt (P.move t) (P.jac t x) univ x :=
    ((P.regular t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have e := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ d
    (P.homeomorph t).injective.injOn (fun x => ‖fderiv ℝ Z x‖^2)
  rw [image_univ,show range (P.move t) = univ from (P.homeomorph t).surjective.range_eq,
    setIntegral_univ,setIntegral_univ] at e
  rw [e,← integral_const_mul]
  have a := ((cz.comp ((P.regular t).of_le (by simp))).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (μ := volume) (p := 2)
      ((kz.comp_homeomorph (P.homeomorph t)).fderiv ℝ)
  apply integral_mono ((memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a)
  · apply Continuous.integrable_of_hasCompactSupport
    · have c := P.jac_smooth.continuous.comp
        ((continuous_const (y := t)).prodMk (continuous_id (X := Space)))
      exact continuous_const.mul ((cdet.comp c).abs.smul
        (((cz.continuous_fderiv one_ne_zero).comp (P.regular t).continuous).norm.pow 2))
    · simp only [smul_eq_mul,sq]
      exact (((((kz.fderiv ℝ).comp_homeomorph (P.homeomorph t)).norm).mul_right).mul_left).mul_left
  · intro x
    dsimp only
    rw [fderiv_comp x (cz.differentiable one_ne_zero _) ((P.regular t).differentiable (by simp) _),
      smul_eq_mul]
    refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)).trans_eq (by ring)

/-- Translates of a dyadic Jacobian increment have uniformly comparable L² size. -/
theorem orbitJac_shift : StencilShift (P.orbitJac cu ku) := by
  intro n a
  obtain ⟨C,c,h⟩ := P.jac_bound a
  refine ⟨√C,sqrt_nonneg _,fun j m hm => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt c,P.orbitJac_mass cu ku,P.orbitJac_mass cu ku,
    show P.move 0 = id from funext P.zero,Function.comp_id]
  refine P.jac_integral (shiftedMotion_smooth P cu n j) (P.shifted_compact ku n j)
    _ _ (h _ ?_)
  rw [nsmul_eq_mul]
  have p := dyStep_pos j
  have q : dyStep j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) q).trans (by exact_mod_cast hm)⟩

omit ku in
/-- Differentiation commutes with translated differences of the displacement. -/
theorem orbitJac_point (n j : ℕ) (t : ℝ) (x : Space) :
    fderiv ℝ (shiftedMotion P U n j ∘ P.move t) x =
      Δ_[dyStep j] ^[n] (fun z => fderiv ℝ (U ∘ P.move z) x) t := by
  have e (m) (z : ℝ) : shiftedMotion P U m j ∘ P.move z =
      fun y => Δ_[dyStep j] ^[m] (fun r => U (P.move r y)) z := by
    funext y
    simp only [Function.comp_apply,shiftedMotion,← P.add]
    rw [fwdDiff_iter_comp_add (f := fun r => U (P.move r y)),zero_add]
  rw [e]
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have c (z : ℝ) : Differentiable ℝ (fun y => Δ_[dyStep j] ^[n]
        (fun r => U (P.move r y)) z) := by
      rw [← e]
      exact ((shiftedMotion_smooth P cu _ _).differentiable one_ne_zero).comp
        ((P.regular z).differentiable (by simp))
    simp only [Function.iterate_succ_apply',fwdDiff]
    rw [← ih,← ih,← fderiv_sub (c _ x) (c _ x)]
    rfl

theorem orbitJac_point_mass (n j : ℕ) (t : ℝ) :
    ‖Δ_[dyStep j] ^[n] (P.orbitJac cu ku) t‖^2 =
      ∫ x, ‖Δ_[dyStep j] ^[n] (fun z => fderiv ℝ (U ∘ P.move z) x) t‖^2 := by
  rw [P.orbitJac_mass cu ku]
  simp_rw [P.orbitJac_point cu]
