/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingNewtonMass

/-! # A cubic regularization of the Newtonian potential -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian.Smooth
open Fields Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
open Fields.QSRank Forms Vacuum


def potential (u : ℝ) : ℝ :=
  if u ≤ 1 then (35 - 35*u + 21*u^2 - 5*u^3)/16 else u ^ (-(1/2 : ℝ))

def profile (u : ℝ) : ℝ :=
  if u ≤ 1 then (35 - 42*u + 15*u^2)/8 else u ^ (-(3/2 : ℝ))

def slope (u : ℝ) : ℝ :=
  if u ≤ 1 then (-21+15*u)/4 else -(3/2)*u ^ (-(5/2 : ℝ))

def curvature (u : ℝ) : ℝ :=
  if u ≤ 1 then 15/4 else (15/4)*u ^ (-(7/2 : ℝ))

def F (x : Space) : ℝ := potential (‖x‖^2)
def P (x : Space) : Space := profile (‖x‖^2) • x
def Y (x : Space) := -P x
def G (x : Space) : ℝ := 105/8 * (max (1 - ‖x‖^2) 0)^2

private theorem glue {f a b c : ℝ → ℝ}
    (left : ∀ u ≤ 1, f u = a u) (right : ∀ u ≥ 1, f u = b u)
    (dl : ∀ u ≤ 1, HasDerivAt a (c u) u)
    (dr : ∀ u ≥ 1, HasDerivAt b (c u) u)
    (u : ℝ) : HasDerivAt f (c u) u := by
  rcases lt_trichotomy u 1 with h|h|h
  · exact (dl u h.le).congr_of_eventuallyEq
      ((gt_mem_nhds h : ∀ᶠ t in 𝓝 u, t < 1).mono fun t ht => left t ht.le)
  · subst u
    have l : HasDerivWithinAt f (c 1) (Iic 1) 1 :=
      (dl 1 le_rfl).hasDerivWithinAt.congr left (left 1 le_rfl)
    have r : HasDerivWithinAt f (c 1) (Ici 1) 1 :=
      (dr 1 le_rfl).hasDerivWithinAt.congr right (right 1 le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using l.union r
  · exact (dr u h.le).congr_of_eventuallyEq
      ((lt_mem_nhds h : ∀ᶠ t in 𝓝 u, 1 < t).mono fun t ht => right t ht.le)

private theorem profile_right (u : ℝ) (hu : 1 ≤ u) : profile u = u ^ (-(3/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [profile]
  · rw [profile,ite_eq_right e.not_ge]

private theorem slope_right (u : ℝ) (hu : 1 ≤ u) : slope u = -(3/2)*u ^ (-(5/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [slope]
  · rw [slope,ite_eq_right e.not_ge]

private theorem potential_right (u : ℝ) (hu : 1 ≤ u) : potential u = u ^ (-(1/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [potential]
  · rw [potential,ite_eq_right e.not_ge]

private theorem curvature_right (u : ℝ) (hu : 1 ≤ u) : curvature u = (15/4)*u ^ (-(7/2 : ℝ)) := by
  rcases hu.eq_or_lt with e|e
  · subst u; norm_num [curvature]
  · rw [curvature,ite_eq_right e.not_ge]

theorem dslope (u : ℝ) : HasDerivAt slope (curvature u) u := by
  refine glue (a := fun t => (-21+15*t)/4) (fun t ht => ite_eq_left ht) slope_right ?_ ?_ u
  · intro t ht
    rw [curvature,ite_eq_left ht]
    simpa using (((hasDerivAt_id' t).const_mul 15).const_add (-21)).div_const 4
  · intro t ht
    rw [curvature_right t ht]
    convert ((hasDerivAt_id' t).rpow_const (p := -(5/2 : ℝ))
      (Or.inl (show t ≠ 0 by linarith))).const_mul (-(3/2)) using 1
    norm_num
    ring

theorem dprofile (u : ℝ) : HasDerivAt profile (slope u) u := by
  refine glue (a := fun t => (35-42*t+15*t^2)/8) (fun t ht => ite_eq_left ht) profile_right ?_ ?_ u
  · intro t ht
    rw [slope,ite_eq_left ht]
    convert ((((hasDerivAt_id' t).const_mul 42).const_sub 35).add
      (((hasDerivAt_id' t).pow 2).const_mul 15)).div_const 8 using 1
    ring
  · intro t ht
    rw [slope_right t ht]
    convert (hasDerivAt_id' t).rpow_const (p := -(3/2 : ℝ))
      (Or.inl (show t ≠ 0 by linarith)) using 1
    norm_num

theorem dpotential (u : ℝ) : HasDerivAt potential (-profile u / 2) u := by
  refine glue (a := fun t => (35-35*t+21*t^2-5*t^3)/16) (c := fun t => -profile t / 2)
    (fun t ht => ite_eq_left ht) potential_right ?_ ?_ u
  · intro t ht
    rw [profile,ite_eq_left ht]
    convert (((((hasDerivAt_id' t).const_mul 35).const_sub 35).add
      (((hasDerivAt_id' t).pow 2).const_mul 21)).sub
      (((hasDerivAt_id' t).pow 3).const_mul 5)).div_const 16 using 1
    ring
  · intro t ht
    rw [profile_right t ht]
    convert (hasDerivAt_id' t).rpow_const (p := -(1/2 : ℝ))
      (Or.inl (show t ≠ 0 by linarith)) using 1
    norm_num
    ring


theorem regular_slope : ContDiff ℝ 1 slope := by
  have l : ContinuousOn curvature (Iic 1) :=
    (continuousOn_const (c := (15/4 : ℝ))).congr fun _ hu => ite_eq_left hu
  have r : ContinuousOn curvature (Ici 1) := by
    apply ContinuousOn.congr _ (show EqOn curvature _ (Ici 1) from fun u hu => curvature_right u hu)
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx =>
      Or.inl (show x ≠ 0 by have := mem_Ici.mp hx; linarith)))
  have cs : Continuous curvature := by
    simpa only [Iic_union_Ici,continuousOn_univ] using
      l.union_of_isClosed r isClosed_Iic isClosed_Ici
  apply (contDiff_succ_iff_deriv (n := 0)).mpr
  refine ⟨fun x => (dslope x).differentiableAt, by simp, ?_⟩
  rw [show deriv slope = curvature from funext fun x => (dslope x).deriv]
  exact contDiff_zero.mpr cs

theorem regular_profile : ContDiff ℝ 2 profile := by
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (dprofile x).differentiableAt, by simp, ?_⟩
  rw [show deriv profile = slope from funext fun x => (dprofile x).deriv]
  exact regular_slope

theorem regular_potential : ContDiff ℝ 3 potential := by
  apply (contDiff_succ_iff_deriv (n := 2)).mpr
  refine ⟨fun x => (dpotential x).differentiableAt, by simp, ?_⟩
  rw [show deriv potential = (fun x => -profile x / 2) from funext fun x => (dpotential x).deriv]
  exact regular_profile.neg.div_const 2

theorem regular : ContDiff ℝ 3 F :=
  regular_potential.comp (by simp only [← real_inner_self_eq_norm_sq]; exact contDiff_id.inner ℝ contDiff_id : ContDiff ℝ _ (fun x : Space => ‖x‖^2))

theorem regular_P : ContDiff ℝ 2 P :=
  (regular_profile.comp (by simp only [← real_inner_self_eq_norm_sq]; exact contDiff_id.inner ℝ contDiff_id : ContDiff ℝ _ (fun x : Space => ‖x‖^2))).smul contDiff_id

theorem grad (x : Space) : gradient F x = Y x := by
  suffices h : HasGradientAt F (-P x) x from h.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert (dpotential (‖x‖^2)).comp_hasFDerivAt x (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq using 1
  · rfl
  ext v
  simp [P]
  ring

theorem outside {x : Space} (hx : 1 ≤ ‖x‖) : F x = 1 / ‖x‖ := by
  rw [F,potential_right _ (by nlinarith),Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg x),one_div]

theorem outside_P {x : Space} (hx : 1 ≤ ‖x‖) : P x = inverseCube x := by
  rw [P,inverseCube,profile_right _ (by nlinarith),Real.rpow_neg (by positivity),
    show (3/2 : ℝ) = (1/2 : ℝ) * ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg x)]

theorem outside_G {x : Space} (hx : 1 ≤ ‖x‖) : G x = 0 := by
  rw [G,max_eq_right (by nlinarith)]
  norm_num

theorem compact_G : HasCompactSupport G := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 1)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun h => hx (outside_G h.le))

theorem div (x : Space) : fieldDiv P x = G x := by
  have h := (dprofile (‖x‖^2)).comp_hasFDerivAt x (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  have e : fieldDiv (id : Space → Space) x = 3 := by
    simp [fieldDiv,divOp,coordVec]
  change fieldDiv (fun y => (profile ∘ fun z : Space => ‖id z‖^2) y • id y) x = _
  erw [fieldDiv_smul h.differentiableAt differentiableAt_id,e,along,h.fderiv]
  simp only [smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,innerSL_apply_apply,id_eq,real_inner_self_eq_norm_sq,
    Function.comp_apply,smul_eq_mul,two_nsmul]
  by_cases hx : ‖x‖^2 ≤ 1
  · rw [G,max_eq_left (by linarith),profile,slope,ite_eq_left hx,ite_eq_left hx]
    ring
  · have hu := le_of_not_ge hx
    have ne : 0 < ‖x‖^2 := by linarith
    rw [outside_G (by nlinarith [norm_nonneg x]),profile_right _ hu,slope_right _ hu,
      show -(3/2 : ℝ) = -(5/2 : ℝ)+1 by norm_num,Real.rpow_add ne,Real.rpow_one]
    ring

theorem regular_Y : ContDiff ℝ 2 Y := regular_P.neg

theorem outside_Y {x : Space} (hx : 1 ≤ ‖x‖) : Y x = -inverseCube x := by
  rw [Y,outside_P hx]

theorem outside_F {x : Space} (hx : 1 ≤ ‖x‖) : F x = Newtonian.F x := by
  rw [outside hx,Newtonian.outside hx]

theorem div_Y (x : Space) : fieldDiv Y x = -G x := by
  change fieldDiv (-P) x = _
  rw [← div,fieldDiv,fieldDiv,fderiv_neg]
  simp [divOp]

theorem regular_G : ContDiff ℝ 1 G := by
  have c : ContDiff ℝ 1 (fderiv ℝ P) := regular_P.fderiv_right (by norm_num)
  rw [show G = fieldDiv P from funext fun x => (div x).symm]
  unfold fieldDiv divOp
  fun_prop

theorem nonneg_G (x : Space) : 0 ≤ G x := by unfold G; positivity

theorem positive_G : 0 < G 0 := by norm_num [G]

open Real

theorem mass_G : (∫ x, G x) = mass := by
  rw [mass_eq_four_pi]
  let f := fun t : ℝ => 105/8 * (max (1-t^2) 0)^2
  have val : (∫ t in Ioi (0 : ℝ), t^2 * f t) = 1 := by
    have eq : (fun t => t^2 * f t) = (Iic 1).indicator (fun t => t^2 * f t) := by
      funext t
      by_cases ht : t ∈ Iic (1 : ℝ)
      · rw [indicator_of_mem ht]
      · have h : 1 < t := lt_of_not_ge ht
        rw [indicator_of_notMem ht]
        simp [f,max_eq_right (show 1-t^2 ≤ 0 by nlinarith)]
    rw [eq,setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one]
    have der (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun x : ℝ => (35*x^3-42*x^5+15*x^7)/8) (t^2 * f t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
      unfold f
      rw [max_eq_left h]
      convert (((((hasDerivAt_id' t).pow 3).const_mul 35).sub
        (((hasDerivAt_id' t).pow 5).const_mul 42)).add
        (((hasDerivAt_id' t).pow 7).const_mul 15)).div_const 8 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      unfold f
      exact (show Continuous (fun t : ℝ => t^2 * (105/8 * (max (1-t^2) 0)^2)) by fun_prop).intervalIntegrable _ _)]
    norm_num
  change (∫ x : Space, f ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f]
  simp [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ π*4/3 by positivity),smul_eq_mul,val]
  ring

end PlasmaLean.Circular.CoilControl.Newtonian.Smooth
